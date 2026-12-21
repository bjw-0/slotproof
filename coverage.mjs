// Node's default report can omit inline scripts. Require both named VM
// scripts in the raw V8 data. Report executable ranges, not source lines.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,readdirSync,readFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const dir=mkdtempSync(join(tmpdir(),'slotproof-coverage-'));
try{
  const result=spawnSync(process.execPath,
    ['--test',fileURLToPath(new URL('test.mjs',import.meta.url))],
    {env:{...process.env,NODE_V8_COVERAGE:dir},stdio:'inherit'});
  if(result.error)throw result.error;
  assert.equal(result.status,0,'The tests must pass before measuring coverage.');
  const scripts=readdirSync(dir).filter(f=>f.endsWith('.json'))
    .flatMap(f=>JSON.parse(readFileSync(join(dir,f),'utf8')).result);
  for(const id of ['engine','verifier']){
    const name=id+'.js';
    const matches=scripts.filter(s=>s.url===name);
    assert.equal(matches.length,1,'Expected exactly one V8 record for '+name);
    const functions=matches[0].functions.filter(f=>f.functionName!=='');
    const ranges=matches[0].functions.flatMap(f=>f.ranges);
    assert.ok(functions.length>0 && ranges.length>functions.length,'Missing coverage data');
    const called=functions.filter(f=>f.ranges[0].count>0);
    const missed=ranges.filter(r=>r.count===0);
    console.log(name,called.length+'/'+functions.length,'named functions,',
      (ranges.length-missed.length)+'/'+ranges.length,'V8 ranges executed');
    for(const r of missed)console.log('Uncovered script offsets',r.startOffset,r.endOffset);
    if(missed.length)process.exitCode=1;
  }
}finally{
  rmSync(dir,{recursive:true,force:true});
}
