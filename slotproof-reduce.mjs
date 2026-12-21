// Node 22 or 24. Run from Slotproof root. Reads index.html without changing it.
// node slotproof-reduce.mjs [--demo] [seed] [case count]
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';

const args=process.argv.slice(2);
const demo=args[0]==='--demo';
if(demo){
  args.shift();
  console.log('Demonstrating a deliberately injected tie-breaking fault in memory.');
}
const seed=Number(args[0]??20261220),count=Number(args[1]??5000);
assert.ok(args.length<=2 && Number.isInteger(seed) && seed>=0 && seed<=0xffffffff);
assert.ok(Number.isInteger(count) && count>0 && count<=100000);
let state=seed;
function random(n){
  state=(Math.imul(state,1664525)+1013904223)>>>0;
  return Math.floor(state*n/4294967296);
}
const source=readFileSync('index.html','utf8').split('<script id="engine">')[1].split('</script>')[0];
const load=code=>vm.runInNewContext(code+'\nplan');
const baseline=load(source);
const target='bytes<choice.bytes';
if(demo)assert.equal(source.split(target).length,2);
const candidate=demo?load(source.replace(target,'bytes<=choice.bytes')):baseline;

// Small integer byte counts and a one-byte page make direct enumeration exact.
function generate(){
  const n=1+random(12),width=2+random(19);
  const jobs=Array.from({length:n},()=>{
    const start=random(width);
    return [start,start+1+random(width-start),1+random(8)];
  });
  const capacity=Math.max(...occupancy({width,jobs}))+random(4);
  return {width,jobs,capacity,size:1+random(capacity+6),duration:1+random(width)};
}
function occupancy({width,jobs}){
  return Array.from({length:width},(_,t)=>
    jobs.reduce((sum,[a,b,x])=>sum+(a<=t && t<b?x:0),0));
}
function oracle(c){
  const used=occupancy(c);
  if(Math.max(...used)>c.capacity)return null;
  let answer={bytes:Infinity};
  for(let start=0;start+c.duration<=c.width;start++){
    const peak=Math.max(...used.slice(start,start+c.duration));
    const bytes=Math.max(0,peak+c.size-c.capacity);
    if(bytes<answer.bytes)answer={start,bytes};
  }
  return answer;
}
function ledger(c){
  return ['gpu '+c.capacity+'B 1B',...c.jobs.map(([a,b,x],i)=>
    'job j'+i+' '+a+' '+b+' '+x+'B'),'ask 0 '+c.width+' '+c.duration+' '+c.size+'B'].join('\n');
}
function observe(plan,c){
  const result=plan(ledger(c));
  return {start:Number(result.best??result.extra.start),bytes:Number(result.extra?.bytes??0n)};
}
function diagnose(c){
  const expected=oracle(c);
  if(!expected)return null;
  if(demo)assert.deepEqual(observe(baseline,c),expected,'baseline mismatch');
  const actual=observe(candidate,c);
  const kind=actual.bytes!==expected.bytes?'capacity':
    actual.start>expected.start?'later tie':actual.start<expected.start?'premature start':null;
  return kind?{kind,expected,actual}:null;
}
function reduce(c,kind){
  let attempts=0;
  function preserves(next){
    assert.ok(++attempts<=20000,'reduction budget exhausted');
    return diagnose(next)?.kind===kind;
  }
  restart:while(true){
    for(let n=c.jobs.length;n>=1;n=Math.floor(n/2)){
      for(let i=0;i+n<=c.jobs.length;i++){
        const trial={...c,jobs:c.jobs.toSpliced(i,n)};
        if(preserves(trial)){c=trial;continue restart}
      }
    }
    for(const key of ['duration','width','size','capacity']){
      const min=key==='width'?Math.max(c.duration,...c.jobs.map(j=>j[1])):1;
      for(let x=min;x<c[key];x++){
        const trial={...c,[key]:x};
        if(preserves(trial)){c=trial;continue restart}
      }
    }
    for(const [i,job] of c.jobs.entries()){
      for(const [k,min] of [0,job[0]+1,1].entries()){
        for(let x=min;x<job[k];x++){
          const trial=structuredClone(c);
          trial.jobs[i][k]=x;
          if(preserves(trial)){c=trial;continue restart}
        }
      }
    }
    break;
  }
  for(let i=0;i<c.jobs.length;i++)assert.ok(!preserves({...c,jobs:c.jobs.toSpliced(i,1)}));
  return {c,attempts};
}
let failed=false;
for(let i=1;i<=count;i++){
  const input=generate(),failure=diagnose(input);
  if(!failure)continue;
  assert.deepEqual(diagnose(input),failure);
  const {c,attempts}=reduce(input,failure.kind);
  const final=diagnose(c);
  assert.equal(final.kind,failure.kind);
  assert.deepEqual(diagnose(c),final);
  console.log(JSON.stringify({demo,seed,caseNumber:i,attempts,originalJobs:input.jobs.length,
    remainingJobs:c.jobs.length,original:ledger(input),failure,reduced:final},null,2));
  console.log(ledger(c));
  failed=true;
  if(!demo)process.exitCode=1;
  break;
}
if(demo && failed)console.log('Synthetic failure reduced and replayed successfully.');
if(!failed){
  assert.ok(!demo,'No synthetic mismatch observed. Increase case count.');
  console.log('Passed',count,'schedules, seed',seed);
}
