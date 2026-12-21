// Optional audit. Run with node mutations.mjs. Only disposable copies change.
import {mkdtempSync,readFileSync,writeFileSync,copyFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';

const html=readFileSync(new URL('index.html',import.meta.url),'utf8');
const verifierEdits=[
  ['exact fit treated as conflict','total > capacity) state.run','total >= capacity) state.run'],
  ['wrong cheaper threshold','proposed - 1n, duration','proposed, duration'],
  ['exact gap rejected','end - state.run >= duration','end - state.run > duration'],
  ['late start accepted','if(current.found!==start)','if(false)'],
  ['minimality skipped','smaller.found!==null','false'],
  ['conflict ignored','if(conflict!==null)','if(false)'],
  ['acquisition before release','releases[b].end<=arrivals[a].start','releases[b].end<arrivals[a].start'],
  ['miss last interval','  interval(until);',''],
  ['accept outside window','start<from||start+duration>until','start<from||start>until'],
  ['erase a prior success','state.run = end;', '{state.run = end;state.found = null;}'],
  ['claim an incomplete slot','end - state.run >= duration','end - state.run >= duration - 1n'],
  ['reset one second early','state.run = end;', 'state.run = end - 1n;'],
  ['skip one-byte checks','if (extra > 0n) advanceRun','if (extra > 1n) advanceRun'],
  ['forget reserved bytes','const total=load+size;','const total=size;']
];
const engineEdits=[
  ['round exact pages up','bytes + page - 1n','bytes + page'],
  ['truncate partial pages','bytes + page - 1n','bytes'],
  ['omit releases','add(job.end,-job.size);',''],
  ['reverse time ordering','a < b ? -1 : a > b ? 1 : 0','a < b ? 1 : a > b ? -1 : 0'],
  ['reject exact gap','cursor+duration<=t)','cursor+duration<t)'],
  ['reject exact suffix','cursor+duration<=until','cursor+duration<until'],
  ['choose last tied optimum','bytes<choice.bytes','bytes<=choice.bytes'],
  ['expire too late','queue[left].end<=start','queue[left].end<start'],
  ['include next interval','spans[right].start<start+duration','spans[right].start<=start+duration'],
  ['extend rejection','end-1n<last?end-1n:last','end<last?end:last']
];
const dir=mkdtempSync(join(tmpdir(),'slotproof-'));
try{
  copyFileSync(new URL('test.mjs',import.meta.url),join(dir,'test.mjs'));
  function run(source,pattern,count){
    writeFileSync(join(dir,'index.html'),source);
    const result=spawnSync(process.execPath,[
      '--test','--test-reporter=tap','--test-name-pattern=^('+pattern+')','test.mjs'
    ],{cwd:dir,encoding:'utf8',timeout:30000});
    if(result.error)throw result.error;
    assert.match(result.stdout,new RegExp('^# tests '+count+'$','m'),'Unexpected test count');
    return result;
  }
  function audit(edits,pattern,count){
    assert.equal(run(html,pattern,count).status,0,'Baseline failed');
    const survivors=[];
    for(const [name,old,replacement] of edits){
      assert.equal(html.split(old).length,2,'Expected one edit site for '+name);
      const result=run(html.replace(old,replacement),pattern,count);
      if(result.status===0){survivors.push(name);continue}
      assert.equal(result.status,1);
      assert.match(result.stdout,new RegExp('^not ok [0-9]+ - ('+pattern+')','m'),'Unexpected runner failure');
      console.log('Detected · '+name);
    }
    assert.deepEqual(survivors,[],'Undetected edits');
  }
  audit(verifierEdits,'challenge|every start',4);
  audit(engineEdits,'page rounding|event sums|independent exhaustive|adjacent reservations',4);
  console.log('Detected all '+(engineEdits.length+verifierEdits.length)+' selected faults.');
}finally{
  rmSync(dir,{recursive:true,force:true});
}
