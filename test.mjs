import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';

// Exercise the very script that ships, without maintaining a second implementation.
const html=readFileSync(new URL('./index.html',import.meta.url),'utf8');
// Give V8 stable source names. Keep the two scripts in separate realms.
function embedded(id){
  const marker='<script id="'+id+'">';
  assert.equal(html.split(marker).length,2,'Expected one '+id+' script');
  const source=html.split(marker)[1].split('</script>')[0];
  const context=vm.createContext({});
  vm.runInContext(source,context,{filename:id+'.js'});
  return context;
}
const {plan,inspectStart,parse:ledgerOf,compareTimes,eventMap}=embedded('engine');
const {checkClaim:verify,advanceRun}=embedded('verifier');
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
      const needs=starts.map(i=>Math.max(...excess.slice(i,i+duration)));
      const minimum=Math.min(...needs);
      if (first===undefined) {
        assert.equal(p.extra.bytes,BigInt(minimum));
        assert.equal(p.extra.start,BigInt(needs.indexOf(minimum)));
      } else assert.equal(p.extra,null);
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

test('overlapping jobs, shifted windows, fractional last pages and all rejected starts',()=>{
  let state=17411;
  function pick(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(n*state/4294967296)}
  for(let i=0;i<5000;i++){
    const page=2**pick(5), cap=page*(1+pick(10))+pick(page);
    const begin=1+pick(9),end=begin+1+pick(15),duration=1+pick(end-begin),size=1+pick(cap+page);
    const use=Array(32).fill(0),lines=['gpu '+cap+'B '+page+'B'];
    const round=x=>page*Math.ceil(x/page);
    for(let j=0;j<12;j++){
      const a=pick(31),b=a+1+pick(32-a),n=1+pick(3*page);
      if(use.slice(a,b).some(x=>x+round(n)>cap))continue;
      lines.push('job j'+j+' '+a+' '+b+' '+n+'B');
      for(let t=a;t<b;t++)use[t]+=round(n);
    }
    lines.push('ask '+begin+' '+end+' '+duration+' '+size+'B');
    const result=plan(lines.join('\n'));
    const refused=[];
    let best=null;
    for(let t=begin;t<=end-duration;t++){
      if(use.slice(t,t+duration).every(x=>x+round(size)<=cap)){best=BigInt(t);break}
      refused.push(t);
    }
    assert.equal(result.best,best,lines.join('\n'));
    const covered=[];
    for(const w of result.proof)for(let t=Number(w.first);t<=Number(w.through);t++){
      const witness=Math.max(t,Number(w.t));
      assert.ok(witness<t+duration&&witness<Number(w.end)&&w.deficit>0n);
      assert.equal(BigInt(use[witness]+round(size)-cap),w.deficit);
      covered.push(t);
    }
    assert.deepEqual(covered,refused);
  }
});

test('exact source size, CRLF, comments, tabs and a job after ask',()=>{
  const prefix='# simulation\r\ngpu\t8B 2B\r\nask 0 10 3 4B\r\njob a 0 2 6B\r\n#';
  const src=prefix.padEnd(524288,'x');
  assert.equal(plan(src).best,2n);
  assert.throws(()=>plan(src+'x'),/Expected text/);
});
test('32-byte identifier and 30-digit time are accepted, longer fields are rejected',()=>{
  const job='job '+'x'.repeat(32)+' 0 1 2B';
  const request='ask 0 '+'9'.repeat(30)+' 1 1B';
  assert.equal(plan(base+job+'\n'+request).best,0n);
  assert.throws(()=>plan(base+job.replace('x','xx')+'\n'+request),/job ID/);
  assert.throws(()=>plan(base+job+'\n'+request.replace('9','99')),/integer seconds/);
});
test('the same exact capacity in all five memory units',()=>{
  for(const size of ['1TiB','1024GiB','1048576MiB','1073741824KiB','1099511627776B']){
    const result=plan('gpu '+size+' 1B\nask 0 1 1 1TiB');
    assert.equal(result.capacity,2n**40n);
    assert.equal(result.best,0n);
  }
});
test('an early feasible gap cannot hide a later invalid reservation',()=>{
  assert.throws(()=>solve('job blocker 4 5 8B\njob a 15 18 6B\njob b 16 19 4B'),/second 16 by 2 B/);
});

// Independent certificate audit for horizons too large to enumerate.
// Recount all jobs at each boundary, without using sweep deltas or spans.
// An interval [t,end) defeats every start in [t-duration+1,end).
function auditCertificate({jobs,capacity,from,until,duration,size,best,proof}){
  const changes=jobs.flatMap(j=>[j.start,j.end]);
  const load=t=>jobs.reduce((sum,j)=>sum+(j.start<=t && t<j.end?j.size:0n),0n);
  const last=until-duration;
  let next=from;
  for(const {first,through,t,end,deficit} of proof){
    assert.equal(first,next,'broken prefix');
    assert.ok(first<=through && through<=last,'illegal start range');
    assert.ok(from<=t && t<end && end<=until,'invalid witness');
    assert.ok(t<first+duration && through<end,'missing overlap');
    assert.ok(deficit>0n,'no shortage');
    for(const at of [t,...changes.filter(x=>t<x && x<end)]){
      assert.equal(load(at)+size-capacity,deficit,'incorrect deficit');
    }
    next=through+1n;
  }
  assert.equal(next,best??last+1n,'incomplete coverage');
  if(best!==null){
    assert.ok(from<=best && best<=last,'illegal placement');
    for(const at of [best,...changes.filter(x=>best<x && x<best+duration)]){
      assert.ok(load(at)+size<=capacity,'placement conflicts');
    }
  }
}

test('certificates near 10^30 seconds survive translation and exact time dilation',()=>{
  const origin=10n**30n-10n**25n;
  for(const scale of [1n,2n**60n+1n,10n**21n]){
    const clock=n=>origin+scale*BigInt(n);
    const rows=['gpu 15B 4B',...[[0,6,5],[4,9,1],[7,10,5],[13,17,9]].map(
      ([a,b,n],i)=>'job j'+i+' '+clock(a)+' '+clock(b)+' '+n+'B')];
    for(const [d,expected] of [[1,6],[2,10],[3,10],[4,null],[20,null]]){
      const p=plan([...rows,'ask '+origin+' '+clock(20)+' '+scale*BigInt(d)+' 5B'].join('\n'));
      assert.equal(p.best,expected===null?null:clock(expected));
      auditCertificate(p);
    }
  }
});

test('the auditor rejects forged coverage, wrong deficits and an unsafe winner',()=>{
  const p=solve('job x 0 5 8B');
  auditCertificate(p);
  const forge=patch=>({...p,proof:[{...p.proof[0],...patch}]});
  assert.throws(()=>auditCertificate(forge({first:1n})),/broken prefix/);
  assert.throws(()=>auditCertificate(forge({deficit:1n})),/incorrect deficit/);
  assert.throws(()=>auditCertificate(forge({end:6n})),/incorrect deficit/);
  assert.throws(()=>auditCertificate(forge({t:3n})),/missing overlap/);
  assert.throws(()=>auditCertificate({...p,best:null}),/incomplete coverage/);
  assert.throws(()=>auditCertificate({...forge({through:3n}),best:4n}),/placement conflicts/);
});

test('maximum job count with 10,000 distinct rejection witnesses',()=>{
  const rows=['gpu 2B 1B','ask 0 10001 1 2B'];
  for(let t=0;t<10000;t++)rows.push('job j'+t+' '+t+' '+(t+1)+' '+(1+t%2)+'B');
  const p=plan(rows.join('\n'));
  assert.equal(p.best,10000n);
  assert.equal(p.proof.length,10000);
  for(const [i,w] of p.proof.entries()){
    assert.equal(w.first,BigInt(i));
    assert.equal(w.through,w.first);
    assert.equal(w.deficit,BigInt(1+i%2));
  }
});

// Metamorphic tests pair the same input with a change whose direction
// is fixed by the Lean relax and noDelay theorems. Keep page size fixed.
test('relaxing one constraint cannot postpone a feasible start',()=>{
  let state=9173, feasible=0, moved=0;
  const pick=n=>{
    state=(Math.imul(state,1664525)+1013904223)>>>0;
    return Math.floor(n*state/4294967296);
  };
  for(let i=0;i<1200;i++){
    const page=2**pick(6), cap=page*6+pick(page);
    const jobs=Array.from({length:6},(_,j)=>{
      const start=pick(20);
      return 'job j'+j+' '+start+' '+(start+1+pick(9))+' '+(1+pick(page))+'B';
    });
    const duration=2+pick(8), size=2+pick(6*page-1);
    const run=(c,lines,d,n)=>plan(['gpu '+c+'B '+page+'B',...lines,'ask 1 26 '+d+' '+n+'B'].join('\n'));
    const original=run(cap,jobs,duration,size);
    if(original.best===null)continue;
    feasible++;
    for(const relaxed of [
      run(cap+page,jobs,duration,size),run(cap,jobs.slice(1),duration,size),
      run(cap,jobs,duration,Math.max(1,size-page)),run(cap,jobs,duration-1,size)
    ]){
      auditCertificate(relaxed);
      assert.ok(relaxed.best!==null && relaxed.best<=original.best,'case '+i);
      if(relaxed.best<original.best)moved++;
    }
  }
  assert.ok(feasible>600 && moved>100,'exercise both stability and strict improvement');
});

test('splitting a reservation at a touching endpoint preserves occupancy',()=>{
  for(let cut=1;cut<20;cut++)for(let d=1;d<=12;d++){
    const run=jobs=>plan('gpu 15B 4B\n'+jobs+'\njob peak 8 10 1B\nask 0 30 '+d+' 4B');
    const a=run('job x 0 20 7B');
    const b=run('job x 0 '+cut+' 7B\njob y '+cut+' 20 7B');
    assert.equal(a.best,b.best);
    assert.equal(a.peak,b.peak);
    auditCertificate(a);
    auditCertificate(b);
  }
});

test('minimum capacity repairs a rejected window and one byte less fails',()=>{
  const run=cap=>plan('gpu '+cap+'B 4B\njob a 0 7 12B\njob b 7 10 8B\njob c 10 12 12B\nask 2 12 3 7B');
  const p=run(13n);
  assert.equal(p.best,null);
  assert.equal(p.extra.bytes,3n);
  assert.equal(p.extra.start,7n);
  assert.equal(run(13n+p.extra.bytes).best,p.extra.start);
  assert.equal(run(12n+p.extra.bytes).best,null);
});

test('a short valley cannot lower the required capacity, even at 30 digits',()=>{
  const t=10n**29n;
  const p=plan(`gpu 8B 1B
job a 0 ${t} 7B
job b ${t+1n} ${t+6n} 5B
ask 0 ${t+6n} 3 9B`);
  assert.equal(p.extra.bytes,6n);
  assert.equal(p.extra.start,t);
});

// Independent oracle for large horizons. Recount input reservations at
// each boundary. At any fixed capacity a blocking span [a,b) forbids
// integer starts in [a-duration+1,b). Merge those ranges to find a gap.
function capacityOracle(jobs,capacity,size,duration,from,until){
  const cuts=[...new Set([from,until,...jobs.flatMap(j=>[j.start,j.end])
    .filter(t=>from<t&&t<until)])].sort((a,b)=>a<b?-1:a>b?1:0);
  const blocks=cuts.slice(0,-1).map((a,i)=>{
    const load=jobs.reduce((n,j)=>j.start<=a&&a<j.end?n+j.size:n,0n);
    return {lo:a-duration+1n,hi:cuts[i+1],need:load+size-capacity};
  });
  function feasible(extra){
    let gap=from;
    for(const b of blocks){
      if(b.need<=extra||b.hi<=gap)continue;
      if(gap<b.lo)break;
      gap=b.hi;
    }
    return gap+duration<=until?gap:null;
  }
  let low=0n, high=size; // existing allocations already fit
  while(low<high){
    const mid=(low+high)/2n;
    if(feasible(mid)===null)low=mid+1n;
    else high=mid;
  }
  return {bytes:low,start:feasible(low)};
}

test('independent capacity search on 600 shifted, overlapping large ledgers',()=>{
  let seed=41391, repaired=0, feasible=0;
  function pick(n){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return BigInt(Math.floor(n*seed/4294967296));
  }
  for(let i=0;i<600;i++){
    const origin=10n**29n+pick(10000), step=10n**17n+pick(100);
    const page=1n<<pick(41), round=x=>(x+page-1n)/page*page;
    const from=origin+step*3n, until=origin+step*35n;
    const duration=(1n+pick(31))*step+pick(2);
    const jobs=[], lines=[];
    for(let j=0;j<24;j++){
      const start=origin+step*pick(38);
      const end=start+step*(1n+pick(14));
      const bytes=pick(20)*page+1n;
      jobs.push({start,end,size:round(bytes)});
      lines.push(`job j${j} ${start} ${end} ${bytes}B`);
    }
    const peak=jobs.reduce((peak,{start:t})=>{
      const use=jobs.reduce((n,j)=>j.start<=t&&t<j.end?n+j.size:n,0n);
      return use>peak?use:peak;
    },0n);
    const cap=peak+page-1n;
    const raw=i%3===0?1n:pick(140)*page+1n;
    const want=capacityOracle(jobs,cap,round(raw),duration,from,until);
    const solveAt=extra=>plan([`gpu ${cap+extra}B ${page}B`,...lines,
      `ask ${from} ${until} ${duration} ${raw}B`].join('\n'));
    const answer=solveAt(0n);
    const original={jobs,capacity:cap,size:round(raw),duration,from,until};
    assert.ok(verify(original,String(want.start),String(want.bytes)).ok);
    assert.ok(!verify(original,String(want.start),String(want.bytes+1n)).ok);
    if(want.bytes===0n){
      feasible++;
      assert.equal(answer.best,want.start);
      assert.equal(answer.extra,null);
    }else{
      repaired++;
      assert.equal(answer.best,null);
      assert.equal(answer.extra.bytes,want.bytes);
      assert.equal(answer.extra.start,want.start);
      assert.equal(solveAt(want.bytes).best,want.start);
      assert.equal(solveAt(want.bytes-1n).best,null);
    }
  }
  assert.ok(repaired>100&&feasible>100);
});

test('10,000 short valleys cannot hide the true two-second maximum',()=>{
  const rows=['gpu 16B 1B','ask 0 20000 2 10B'];
  for(let i=0;i<10000;i++)rows.push(`job j${i} ${2*i} ${2*i+1} ${i===9999?7:16}B`);
  const p=plan(rows.join('\n'));
  assert.equal(p.best,null);
  assert.equal(p.extra.start,19997n);
  assert.equal(p.extra.bytes,1n);
});

test('inspect distinguishes first conflict from peak and respects release boundaries',()=>{
  const p=plan('gpu 10B 1B\njob a 0 5 7B\njob b 5 7 9B\njob c 7 8 10B\nask 0 10 4 4B');
  const r=inspectStart(p,'3');
  assert.equal(r.firstConflict,3n);
  assert.equal(r.at,5n);
  assert.equal(r.headroom,-3n);
  assert.equal(r.active.length,1);
  assert.equal(r.active[0].id,'b');
});

test('inspect ignores a partial page and reports an oversized request without jobs',()=>{
  const p=plan('gpu 11B 4B\nask 0 3 1 1B');
  assert.equal(inspectStart(p,'2').available,4n);
  const r=inspectStart(plan('gpu 11B 4B\nask 0 3 1 9B'),'0');
  assert.equal(r.active.length,0);
  assert.equal(r.headroom,-1n);
  assert.equal(r.firstConflict,0n);
});

test('inspect accepts the final legal 30-digit start and rejects invalid tokens',()=>{
  const t=10n**29n;
  const p=plan(base+'ask '+t+' '+(t+7n)+' 2 4B');
  assert.equal(inspectStart(p,String(t+5n)).end,t+7n);
  for(const token of [String(t-1n),String(t+6n),'','+2','1e5','-1','02','1.0','４','3\n','1'.repeat(31),null,0])
    assert.throws(()=>inspectStart(p,token),/Enter|Choose/);
});

test('inspect every legal start against the six-second oracle',()=>{
  let checked=0;
  for(let mask=0;mask<729;mask++){
    const load=Array.from({length:6},(_,i)=>Math.floor(mask/3**i)%3*4);
    const rows=load.map((n,i)=>n?'job j'+i+' '+i+' '+(i+1)+' '+n+'B':'').join('\n');
    for(let d=1;d<=6;d++)for(const size of [2,4,6,10]){
      const p=plan(base+rows+'\nask 0 6 '+d+' '+size+'B');
      for(let s=0;s+d<=6;s++){
        const window=load.slice(s,s+d), peak=Math.max(...window);
        const first=window.findIndex(n=>n+size>8);
        const r=inspectStart(p,String(s));
        assert.equal(r.firstConflict,first<0?null:BigInt(s+first));
        assert.equal(r.peak,BigInt(peak));
        assert.equal(r.at,BigInt(s+window.indexOf(peak)));
        assert.equal(r.available,BigInt(Math.max(0,8-peak-size)));
        assert.equal(r.active.reduce((sum,j)=>sum+j.size,0n),r.peak);
        checked++;
      }
    }
  }
  assert.equal(checked,61236);
});


test('challenge reports a conflict, earlier start or cheaper alternative',()=>{
  const l=ledgerOf(base+'job load 0 3 8B\n'+ask);
  assert.equal(verify(l,'3','0').ok,true);
  assert.match(verify(l,'1','0').reason,/Conflict at 1 s/);
  assert.match(verify(l,'4','0').reason,/earlier start works at 3 s/);
  assert.match(verify(l,'0','4').reason,/One byte less already works at 3 s/);
  const full=ledgerOf(base+'job load 0 10 8B\n'+ask);
  assert.equal(verify(full,'0','4').ok,true);
  assert.match(verify(full,'0','3').reason,/Conflict/);
  assert.match(verify(full,'0','5').reason,/One byte less/);
  assert.match(verify(full,'1','4').reason,/earlier/);
});

test('challenge handles a release tie, a late overload and exact huge amounts',()=>{
  const l=ledgerOf(base+'job a 0 3 8B\njob b 3 10 8B\n'+ask);
  assert.ok(verify(l,'0','4').ok);
  const bad=ledgerOf(base+ask+'\njob extra 20 21 9B');
  assert.throws(()=>verify(bad,'0','0'),/Existing jobs/);
  const n=10n**29n;
  const huge=ledgerOf('gpu 1B 1B\nask '+n+' '+(n+1n)+' 1 '+n+'TiB');
  assert.ok(verify(huge,String(n),String(n*1024n**4n-1n)).ok);
});

test('challenge rejects invalid and out-of-domain tokens',()=>{
  const l=ledgerOf(base+ask);
  for(const x of ['','0.1',' 1','-1','00','1e2','４','0\n',{},null,'1'.repeat(45)]){
    assert.throws(()=>verify(l,x,'0'),/digits/);
    assert.throws(()=>verify(l,'0',x),/digits/);
  }
  assert.throws(()=>verify(l,'8','0'),/outside/);
});

test('every start and every plausible byte increase on all four-second traces',()=>{
  let claims=0;
  for(let mask=0;mask<81;mask++){
    const loads=Array.from({length:4},(_,i)=>Math.floor(mask/3**i)%3*4);
    const rows=loads.map((x,i)=>x?'job j'+i+' '+i+' '+(i+1)+' '+x+'B':'').join('\n');
    for(let d=1;d<=4;d++)for(const size of [2,4,6,10]){
      const l=ledgerOf(base+rows+'\nask 0 4 '+d+' '+size+'B');
      const costs=Array.from({length:5-d},(_,s)=>Math.max(0,...loads.slice(s,s+d).map(x=>x+size-8)));
      const minimum=Math.min(...costs);
      for(let s=0;s<costs.length;s++)for(let b=0;b<=size+1;b++){
        assert.equal(verify(l,String(s),String(b)).ok,b===minimum&&s===costs.indexOf(minimum));
        claims++;
      }
    }
  }
  assert.equal(claims,24300);
});

test('page rounding uses the smallest whole allocation across all encodable powers',()=>{
  // A 30-digit TiB value can express powers through 2^139 bytes.
  for(let exponent=0;exponent<=139;exponent++){
    const unit=exponent<40?'B':'TiB';
    const scale=unit==='B'?1n:1024n**4n;
    const page=1n<<BigInt(exponent), count=page/scale;
    for(const n of [count-1n,count,count+1n]){
      if(n===0n)continue;
      const ledger=ledgerOf('gpu '+count+unit+' '+count+unit+'\njob x 0 1 '+n+unit+'\nask 0 1 1 '+n+unit);
      // Characterize the result without repeating the ceiling formula.
      for(const actual of [ledger.size,ledger.jobs[0].size]){
        assert.equal(actual%page,0n);
        assert.ok(n*scale<=actual && actual<n*scale+page);
      }
    }
  }
});

test('event sums match direct occupancy at tied 30-digit boundaries',()=>{
  const origin=10n**29n;
  assert.equal(compareTimes(origin,origin),0);
  assert.equal(compareTimes(origin,origin+1n),-1);
  assert.equal(compareTimes(origin+1n,origin),1);
  const jobs=Array.from({length:256},(_,i)=>{
    const start=origin+BigInt(i%19);
    return {start,end:start+BigInt(i%7+1),size:BigInt(i+1)};
  });
  const changes=eventMap(jobs,origin+3n,origin+30n);
  let used=0n;
  for(let t=origin;t<=origin+30n;t++){
    used+=changes.get(t)??0n;
    const direct=jobs.reduce((sum,j)=>sum+(j.start<=t&&t<j.end?j.size:0n),0n);
    assert.equal(used,direct);
  }
  assert.equal(used,0n);
});

test('run counter on eight-second prefixes with split and merged spans',()=>{
  // Recount each second independently. Subdividing a constant-load
  // interval must not change the earliest fit or the current run start.
  for(let bits=0;bits<256;bits++){
    const loads=Array.from({length:8},(_,i)=>bits>>i&1);
    for(let d=1;d<=8;d++){
      const fine={run:0n,found:null}, coarse={run:0n,found:null};
      for(let end=1;end<=8;end++){
        const total=BigInt(loads[end-1]+1);
        advanceRun(fine,BigInt(end),total,1n,BigInt(d));
        const prefix=loads.slice(0,end);
        const first=prefix.findIndex((_,i)=>i+d<=end && prefix.slice(i,i+d).every(x=>x===0));
        assert.equal(fine.found,first<0?null:BigInt(first));
        assert.equal(fine.run,BigInt(prefix.lastIndexOf(1)+1));
        if(end===8||loads[end]!==loads[end-1]){
          advanceRun(coarse,BigInt(end),total,1n,BigInt(d));
          assert.deepEqual(fine,coarse);
        }
      }
    }
  }
});

test('every live queue equals the strict suffix maxima at each window',()=>{
  // A test-only observation just after reading the peak. The reference scans
  // backward from scratch and keeps the latest endpoint on an equal deficit.
  const source=html.split('<script id="engine">')[1].split('</script>')[0];
  const read='const bytes=queue[left].deficit;';
  assert.equal(source.split(read).length,2);
  const traced=source.replace(read,read+' observe(start,bytes,queue.slice(left));');
  let windows=0,spans,duration;
  function observe(start,bytes,queue){
    const expected=[];
    for(const span of spans.toReversed()){
      if(span.end<=start || span.start>=start+duration)continue;
      if(!expected.length || span.deficit>expected.at(-1).deficit)expected.push(span);
    }
    assert.deepEqual(Array.from(queue),expected.reverse());
    assert.equal(bytes,expected[0].deficit);
    windows++;
  }
  const upgrade=vm.runInNewContext(traced+'\nupgrade',{observe});
  const origin=10n**29n;
  for(let pattern=0;pattern<3**6;pattern++){
    let t=origin,code=pattern;
    spans=[1n,3n,2n,1n,4n,2n].map(width=>{
      const start=t,deficit=BigInt(code%3-1);
      code=Math.floor(code/3);
      t+=width;
      return {start,end:t,deficit};
    });
    for(duration=1n;duration<=t-origin;duration++)upgrade(spans,duration,t);
  }
  assert.equal(windows,729*(13+12+9+7+6+2));
});
