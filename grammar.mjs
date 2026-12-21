// Independent, character-by-character ledger reader. No production helpers.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';

const engine=readFileSync(new URL('index.html',import.meta.url),'utf8')
  .split('<script id="engine">')[1].split('</script>')[0];
const parse=vm.runInNewContext(engine+'\nparse');
function requireValid(ok){if(!ok)throw new SyntaxError('invalid ledger')}
const digit=c=>c>='0' && c<='9';
const letter=c=>c>='A' && c<='Z' || c>='a' && c<='z';
function quantity(word,memory=false){
  let n=0n,i=0;
  for(const c of word){
    if(!digit(c))break;
    n=n*10n+BigInt(c.charCodeAt(0)-48);
    i++;
  }
  requireValid(i>=1 && i<=30 && (i===1 || word[0]!=='0'));
  if(!memory){requireValid(i===word.length);return n}
  const exp=['B','KiB','MiB','GiB','TiB'].indexOf(word.slice(i));
  requireValid(exp>=0 && n>0n);
  return n*1024n**BigInt(exp);
}
function* records(text){
  requireValid(typeof text==='string' && text.length<=524288);
  let fields=[],word='';
  for(let i=0;i<=text.length;i++){
    let c=text[i]??'\n';
    if(c==='\r'){c=text[++i];requireValid(c==='\n')}
    if(c===' ' || c==='\t' || c==='\n'){
      if(word)fields.push(word);
      word='';
      if(c==='\n'){
        if(fields.length && !fields[0].startsWith('#'))yield fields;
        fields=[];
      }
    }else{
      requireValid(c>='!' && c<='~');
      word+=c;
    }
  }
}
function reference(text){
  const rows=records(text);
  const header=rows.next().value;
  requireValid(header?.length===3 && header[0]==='gpu');
  const capacity=quantity(header[1],true),page=quantity(header[2],true);
  requireValid(page<=capacity && page.toString(2).lastIndexOf('1')===0);
  const allocate=word=>{
    const n=quantity(word,true);
    return n+(page-n%page)%page;
  };
  const jobs=new Map();
  let request;
  for(const row of rows){
    requireValid(row.length===5);
    const [tag,a,b,c,d]=row;
    const size=allocate(d);
    if(tag==='ask'){
      requireValid(!request);
      const from=quantity(a),until=quantity(b),duration=quantity(c);
      requireValid(duration>0n && duration<=until-from);
      request={from,until,duration,size};
    }else{
      requireValid(tag==='job' && jobs.size<10000 && !jobs.has(a));
      requireValid(a.length<=32 && letter(a[0]));
      for(const ch of a)requireValid(letter(ch)||digit(ch)||ch==='_'||ch==='-');
      const start=quantity(b),end=quantity(c);
      requireValid(start<end);
      jobs.set(a,{id:a,start,end,size});
    }
  }
  requireValid(request);
  return {capacity,page,jobs:[...jobs.values()],...request};
}

let total=0,accepted=0;
function compare(text){
  let expected,actual;
  try{expected=reference(text)}catch(e){if(!(e instanceof SyntaxError))throw e}
  try{actual=structuredClone(parse(text))}catch(e){if(e.name!=='Error')throw e}
  assert.deepEqual(actual,expected,JSON.stringify(text.slice(0,120)));
  total++;
  if(expected)accepted++;
}
const sample='# ok\r\ngpu 8GiB 2KiB\njob A_9-z 0 12 5B\nask 1 23 4 1MiB';
for(let i=0;i<=sample.length;i++){
  const prefix=sample.slice(0,i),suffix=sample.slice(i);
  compare(prefix+suffix.slice(1));
  for(const code of [...Array(128).keys(),160,0x200b,0x2028,0xff11,0xd800]){
    const c=String.fromCharCode(code);
    compare(prefix+c+suffix);
    compare(prefix+c+suffix.slice(1));
  }
}
const header='gpu 8B 4B\n',ask='ask 0 12 2 1B\n',job='job A 1 3 2B\n';
for(const a of ['',header,ask,job])for(const b of ['',header,ask,job])
  for(const c of ['',header,ask,job])compare(a+b+c);
for(const n of [1,29,30,31,32,33]){
  compare(header+ask+'job '+'a'.repeat(n)+' 1 3 2B');
  compare(header+'ask 0 '+'9'.repeat(n)+' 1 '+'1'.repeat(n)+'TiB');
}
for(const p of [0,1,2,3,4,5,7,8,9])compare('gpu 8B '+p+'B\n'+ask);
for(const n of [524287,524288,524289])compare((header+ask+'#').padEnd(n,'x'));
const many=Array.from({length:10001},(_,i)=>'job j'+i+' 1 2 1B\n');
for(const n of [9999,10000,10001])compare(header+ask+many.slice(0,n).join(''));
assert.ok(accepted>0 && accepted<total);
console.log('Grammar comparisons:',total,'accepted:',accepted,'rejected:',total-accepted);
