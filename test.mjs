import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';

// Exercise the very script that ships, without maintaining a second implementation.
const html=readFileSync(new URL('./index.html',import.meta.url),'utf8');
const engine=html.split('<script id="engine">')[1].split('</script>')[0];
const plan=vm.runInNewContext(engine+'\nplan');
const base='gpu 8B 2B\n';
const ask='ask 0 10 3 4B';
const solve=(jobs='')=>plan(base+jobs+'\n'+ask);
test('empty device and zero start',()=>assert.equal(solve().best,0n));
test('adjacent reservations, free run exactly as long as request',()=>{
  assert.equal(solve('job a 0 3 8B\njob b 6 10 8B').best,3n);
  assert.equal(solve('job a 0 4 8B\njob b 6 10 8B').best,null);
  assert.equal(solve('job a 0 7 8B').best,7n);
});
test('ties release and acquire together, independent of input order',()=>{
  const a='job x 0 5 7B', b='job X 5 7 7B';
  const decision=({jobs,...result})=>result; // Raw input preserves the user's order.
  assert.deepEqual(decision(solve(a+'\n'+b)),decision(solve(b+'\n'+a)));
  assert.equal(solve(a+'\n'+b).peak,8n);
});
test('each allocation rounds separately, unaddressable tail and oversize request',()=>{
  assert.equal(solve('job a 0 10 3B\njob b 0 10 1B').best,null);
  assert.equal(plan('gpu 7B 4B\nask 0 1 1 5B').proof[0].deficit,1n);
  assert.equal(plan('gpu 8GiB 2MiB\njob a 0 2 4294967297B\nask 0 2 1 4GiB').proof[0].deficit,2097152n);
});
test('no binary64 rounding or iteration over a huge time horizon',()=>{
  const n=10n**29n;
  const p=plan('gpu 1TiB 1KiB\njob z 0 '+n+' 1024GiB\nask 0 '+(n+2n)+' 2 1B');
  assert.equal(p.best,n);assert.equal(p.size,1024n);assert.equal(p.spans.length,2);
});
test('outside jobs still validated, active at left edge counted',()=>{
  assert.throws(()=>solve('job big 20 30 9B'),/second 20/);
  assert.equal(plan(base+'ask 3 9 1 3B\njob busy 0 6 8B').best,6n);
});
test('spacing, comments and CRLF accepted',()=>{
  assert.equal(plan('# test\r\n\tgpu 8B  2B\r\n'+ask+'\n').best,0n);
});
for(const [name,source] of Object.entries({
  empty:'',notText:null,missingQuery:base,missingDevice:ask,duplicate:base+ask+'\n'+ask,
  header:base+base+ask,badPage:'gpu 6B 3B\n'+ask,zeroPage:'gpu 6B 0B\n'+ask,
  noPage:'gpu 1B 2B\n'+ask,duplicateID:base+'job a 0 1 2B\njob a 1 2 2B\n'+ask,
  badID:base+'job ../a 0 1 1B\n'+ask,decimal:base+ask.replace('4B','0.4B'),
  unit:base+ask+'i',extra:base+ask+' x',negative:base+'ask -1 1 1 2B',
  leadingZero:base+'ask 00 1 1 2B',zero:base+'ask 0 1 0 1B',zeroBytes:base+'ask 0 1 1 0B',
  reversed:base+'job x 8 7 1B\n'+ask,window:base+'ask 0 1 2 1B',unknown:base+ask+'\na',
  cr:base+'\r'+ask,nul:base+'\0'+ask,lookalike:base+ask.replace('4','４'),
  overlong:base+'ask 0 '+'9'.repeat(31)+' 1 4B',tooBig:'#'.repeat(524289)
})) test('reject '+name,()=>assert.throws(()=>plan(source),/Line|Expected|ASCII|Provide/));
test('10000 jobs accepted and 10001 rejected',()=>{
  const many=Array.from({length:10000},(_,i)=>'job j'+i+' '+i+' '+(i+1)+' 6B').join('\n');
  assert.equal(solve(many).best,null);
  assert.throws(()=>solve(many+'\njob last 0 1 1B'),/10000/);
});
test('independent exhaustive oracle checks minimality and every rejection certificate',()=>{
  let cases=0;
  for(let mask=0;mask<729;mask++){
    // Enumerate every six-second trace over loads {0, 3, 6} with 2-byte pages.
    const load=Array.from({length:6},(_,i)=>Math.floor(mask/3**i)%3*3);
    const jobs=load.map((n,i)=>n?'job j'+i+' '+i+' '+(i+1)+' '+n+'B':'').join('\n');
    for(let duration=1;duration<=6;duration++)for(const bytes of [1,3,5,9]){
      const p=plan(base+jobs+'\nask 0 6 '+duration+' '+bytes+'B');
      const excess=load.map(x=>2*Math.ceil(x/2)+2*Math.ceil(bytes/2)-8);
      const starts=Array.from({length:7-duration},(_,i)=>i);
      const first=starts.find(i=>excess.slice(i,i+duration).every(n=>n<=0));
      assert.equal(p.best,first===undefined?null:BigInt(first));
      const reject=[];
      for(const w of p.proof){
        for(let i=Number(w.first);i<=Number(w.through);i++){
          reject.push(i);
          const instant=Math.max(i,Number(w.t));
          assert.ok(instant<Number(w.end) && instant<i+duration);
          assert.ok(w.deficit>0n);
          assert.equal(BigInt(excess[instant]),w.deficit);
        }
      }
      assert.deepEqual(reject,starts.slice(0,first??starts.length));
      cases++;
    }
  }
  assert.equal(cases,17496);
});
