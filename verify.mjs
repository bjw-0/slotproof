// Standalone certificate checker. Uses only Node built-ins.
import {readFileSync,statSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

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
export function reference(text){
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

// A blocking interval [a,b) forbids exactly the integer starts [a-d+1,b).
// Only the union component containing the first legal start matters.
// Interval starts arrive in ascending order, so a gap can never be filled later.
export function firstGap(rows,ledger,extra){
  let candidate=ledger.from, a=ledger.from;
  for(const [stop,load] of rows){
    const b=BigInt(stop);
    if(BigInt(load)+ledger.size>ledger.capacity+extra){
      if(candidate+ledger.duration<=a)break;
      candidate=b;
    }
    a=b;
  }
  return candidate+ledger.duration<=ledger.until ? candidate : null;
}

function check(condition,reason){
  if(!condition)throw new Error(reason);
}
export function verify(text,expectedLedger){
  check(typeof text==='string' && text.length<=4194304,'invalid certificate size');
  const {format,ledger,start,extra,intervals}=JSON.parse(text);
  check(format==='slotproof/1','unsupported format');
  check(typeof start==='string' && typeof extra==='string','expected decimal strings');
  check(expectedLedger===undefined || expectedLedger.replaceAll("\r\n","\n")===ledger.replaceAll("\r\n","\n"),'ledger differs from original');
  const input=reference(ledger);
  const win=quantity(start);
  check(/^(0|[1-9][0-9]{0,43})$/.test(extra),'invalid extra bytes');
  check(Array.isArray(intervals) && intervals.length<=2*input.jobs.length+1,'invalid interval list');

  // Audit the entire ledger, including overloads outside the requested window.
  const events=[[input.from,0n],[input.until,0n]];
  for(const job of input.jobs)events.push([job.start,job.size],[job.end,-job.size]);
  events.sort(([a],[b])=>a<b?-1:a>b?1:0);
  let used=0n,index=0;
  for(let i=0;i<events.length;){
    const t=events[i][0];
    do{used+=events[i++][1]}while(i<events.length && events[i][0]===t);
    check(used<=input.capacity,'overload at '+t);
    if(t<input.from || t>=input.until)continue;
    const row=intervals[index++];
    check(Array.isArray(row) && row.length===2 &&
      row[0]===String(events[i][0]) && row[1]===String(used),'wrong span at '+t);
  }
  check(intervals.length===index,'unexpected trailing spans');
  // Reject unknown or duplicated fields and ambiguous numeric encodings.
  const canonical=JSON.stringify({format,ledger,start,extra,intervals});
  check(text===canonical || text===canonical+'\n','noncanonical certificate');
  const increase=BigInt(extra);
  check(firstGap(intervals,input,increase)===win,'claimed start is not the earliest fit');
  if(increase>0n)check(firstGap(intervals,input,increase-1n)===null,'one byte less works');
  return {start:win,extra:increase,count:index};
}

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  try{
    const [file,original,...rest]=process.argv.slice(2);
    check(file && !rest.length,'usage: node verify.mjs certificate.json [original.txt]');
    check(statSync(file).size<=4194304,'certificate too large');
    if(original!==undefined)check(statSync(original).size<=524288,'original too large');
    const result=verify(readFileSync(file,'utf8'),original===undefined ? undefined : readFileSync(original,'utf8'));
    console.log('Verified',result.count,'intervals. Earliest start',result.start.toString(),
      's. Minimum extra',result.extra.toString(),'B.',original?'Original matches.':'Embedded ledger only.');
  }catch(error){
    console.error('Rejected:',error.message);
    process.exitCode=1;
  }
}
