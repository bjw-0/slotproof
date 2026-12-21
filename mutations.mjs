// Optional audit. Run with node mutations.mjs. Only disposable copies change.
import {mkdtempSync,readFileSync,writeFileSync,copyFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';

const html=readFileSync(new URL('index.html',import.meta.url),'utf8');
const edits=[
  ['exact fit treated as conflict','total>capacity+extra','total>=capacity+extra'],
  ['wrong cheaper threshold','total>=capacity+extra','total>capacity+extra'],
  ['exact gap rejected','end-run>=duration','end-run>duration'],
  ['late start accepted','if(first!==start)','if(false)'],
  ['minimality skipped','extra>0n && cheaper!==null','false'],
  ['conflict ignored','if(conflict!==null)','if(false)'],
  ['acquisition before release','releases[b].end<=arrivals[a].start','releases[b].end<arrivals[a].start'],
  ['miss last interval','  interval(until);',''],
  ['accept outside window','start<from||start+duration>until','start<from||start>until'],
  ['forget reserved bytes','const total=load+size;','const total=size;']
];
const dir=mkdtempSync(join(tmpdir(),'slotproof-'));
try{
  copyFileSync(new URL('test.mjs',import.meta.url),join(dir,'test.mjs'));
  function run(source){
    writeFileSync(join(dir,'index.html'),source);
    const result=spawnSync(process.execPath,[
      '--test','--test-reporter=tap','--test-name-pattern=^(challenge|every start)','test.mjs'
    ],{cwd:dir,encoding:'utf8',timeout:30000});
    if(result.error)throw result.error;
    assert.match(result.stdout,/^# tests 4$/m,'Expected the four verifier tests');
    return result;
  }
  assert.equal(run(html).status,0,'Baseline failed');
  const survivors=[];
  for(const [name,old,replacement] of edits){
    assert.equal(html.split(old).length,2,'Expected one edit site for '+name);
    const result=run(html.replace(old,replacement));
    if(result.status===0){survivors.push(name);continue}
    assert.equal(result.status,1);
    assert.match(result.stdout,/^not ok \d+ - (challenge|every start)/m,'Unexpected runner failure');
    console.log('Detected · '+name);
  }
  assert.deepEqual(survivors,[],'Undetected edits');
  console.log('Detected all '+edits.length+' selected faults.');
}finally{
  rmSync(dir,{recursive:true,force:true});
}
