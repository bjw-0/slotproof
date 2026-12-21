// Independent, character-by-character ledger reader. No production helpers.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';
import {reference} from './verify.mjs';

const engine=readFileSync(new URL('index.html',import.meta.url),'utf8')
  .split('<script id="engine">')[1].split('</script>')[0];
const parse=vm.runInNewContext(engine+'\nparse');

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
