// Cross-check concrete values from the shipped JavaScript against the
// definitions in Slotproof.lean. Only decimal BigInts enter generated Lean.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import vm from 'node:vm';
import {firstGap} from './verify.mjs';

const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const engine=read('index.html').split('<script id="engine">')[1].split('</script>')[0];
const {parse,eventMap,plan}=vm.runInNewContext(engine+'\n({parse,eventMap,plan})');
const checks=[];
function nat(n){
  assert.ok(typeof n==='bigint' && n>=0n);
  return n.toString();
}

for(const power of [0,1,12,21,32,53,64,96,127,139]){
  const page=1n<<BigInt(power);
  const scale=power<96?1n:1024n**4n;
  const unit=scale===1n?'B':'TiB';
  const token=page/scale+unit;
  for(const n of [page/scale-1n,page/scale,page/scale+1n]){
    if(!n)continue;
    const ledger=parse('gpu '+token+' '+token+'\nask 0 1 1 '+n+unit);
    checks.push('example : rounded '+nat(n*scale)+' '+nat(page)+' = '+nat(ledger.size)+' := by decide');
  }
}

// Independent raw byte sizes and timestamps. The Lean side uses direct
// occupancy, while JS accumulates signed changes from the parsed ledger.
for(const origin of [0n,10n**29n]){
  const rows=['gpu 128B 4B'];
  const jobs=[];
  for(const [a,b,size] of [[0n,4n,5n],[1n,4n,7n],[4n,6n,1n],[4n,7n,9n],[5n,8n,4n]]){
    const start=origin+a, end=origin+b;
    rows.push('job j'+jobs.length+' '+start+' '+end+' '+size+'B');
    jobs.push('⟨'+nat(start)+', '+nat(end)+', rounded '+nat(size)+' 4, by decide⟩');
  }
  rows.push('ask '+origin+' '+(origin+9n)+' 2 1B');
  const ledger=parse(rows.join('\n'));
  const spans=plan(rows.join("\n")).spans.map(s=>"("+nat(s.end)+", "+nat(s.used)+")");
  checks.push("example : (intervals ["+jobs.join(", ")+"] "+nat(origin)+" "+nat(origin+9n)+
    ").map (fun s => (s.stop, s.load)) = ["+spans.join(", ")+"] := by simp [intervals, endpoints, List.mergeSort, List.MergeSort.Internal.splitInTwo, List.merge] <;> decide");
  const events=eventMap(ledger.jobs,ledger.from,ledger.until);
  let total=0n;
  for(let t=origin;t<=origin+9n;t++){
    total+=events.get(t)??0n;
    checks.push('example : ((['+jobs.join(', ')+'] : List Reservation).map (activeAt '+nat(t)+')).sum = '+nat(total)+' := by decide');
  }
}
// Check every intermediate counter, including resets after a completed
// fit. Lean folds the entire prefix afresh. JS advances one span at a time.
const verifier=read('index.html').split('<script id="verifier">')[1].split('</script>')[0];
const advanceRun=vm.runInNewContext(verifier+'\nadvanceRun');
for(const origin of [0n,10n**29n]){
  for(const capacity of [8n,9n])for(const duration of [1n,3n,5n,12n]){
    const state={run:origin,found:null}, prefix=[], rows=[];
    for(const [offset,load] of [[1n,8n],[3n,4n],[4n,5n],[6n,6n],[9n,1n],[11n,0n],[12n,8n]]){
      const end=origin+offset;
      advanceRun(state,end,load+4n,capacity,duration);
      prefix.push('⟨'+nat(end)+', '+nat(load)+'⟩');
      // The CLI takes decimal-string rows. Recheck every legal prefix,
      // including fits discovered only after reaching the final boundary.
      rows.push([nat(end),nat(load)]);
      if(offset>=duration){
        const ledger={from:origin,until:end,duration,size:4n,capacity:8n};
        const gap=firstGap(rows,ledger,capacity-8n);
        assert.equal(gap,state.found,'standalone and browser scans disagree');
        checks.push('example : gapScan '+nat(capacity)+' 4 '+nat(duration)+' '+nat(end)+' '+
          nat(origin)+' '+nat(origin)+' ['+prefix.join(', ')+'] = '+
          (gap===null?'none':'some '+nat(gap))+' := by decide');
      }
      const found=state.found===null?'none':'some '+nat(state.found);
      checks.push('example : (['+prefix.join(', ')+'] : List Span).foldl (advance '+
        nat(capacity)+' 4 '+nat(duration)+') ⟨'+nat(origin)+', none⟩ = ⟨'+
        nat(state.run)+', '+found+'⟩ := by decide');
    }
  }
}

const dir=mkdtempSync(join(tmpdir(),'slotproof-lean-'));
try{
  const path=join(dir,'Bridge.lean');
  writeFileSync(path,read('Slotproof.lean')+'\nopen Slotproof\n'+checks.join('\n')+'\n');
  const result=spawnSync('lean',[path],{stdio:'inherit',timeout:120000});
  if(result.error)throw result.error;
  assert.equal(result.status,0,'Lean did not verify the examples');
  console.log('Lean checked',checks.length,'JavaScript results.');
}finally{
  rmSync(dir,{recursive:true,force:true});
}
