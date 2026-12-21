// Cross-check concrete values from the shipped JavaScript against the
// definitions in Slotproof.lean. Only decimal BigInts enter generated Lean.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import vm from 'node:vm';

const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const engine=read('index.html').split('<script id="engine">')[1].split('</script>')[0];
const {parse,eventMap}=vm.runInNewContext(engine+'\n({parse,eventMap})');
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
  const events=eventMap(ledger.jobs,ledger.from,ledger.until);
  let total=0n;
  for(let t=origin;t<=origin+9n;t++){
    total+=events.get(t)??0n;
    checks.push('example : ((['+jobs.join(', ')+'] : List Reservation).map (activeAt '+nat(t)+')).sum = '+nat(total)+' := by decide');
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
