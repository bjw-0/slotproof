import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import vm from 'node:vm';
import {verify} from './verify.mjs';

const html=readFileSync(new URL('index.html',import.meta.url),'utf8');
const script=id=>html.split('<script id="'+id+'">')[1].split('</script>')[0];
const plan=vm.runInNewContext(script('engine')+'\nplan');
const certificate=vm.runInNewContext(script('certificate')+'\ncertificate');
const exportPlan=source=>certificate(source,plan(source));

test('all four-second traces against brute force, including equal optima',()=>{
  for(let code=0;code<81;code++){
    const loads=Array.from({length:4},(_,i)=>Math.floor(code/3**i)%3);
    const jobs=loads.map((x,i)=>x?'job a'+i+' '+i+' '+(i+1)+' '+x+'B':'');
    for(let d=1;d<=4;d++)for(let size=1;size<=3;size++){
      const source=['gpu 2B 1B',...jobs,'ask 0 4 '+d+' '+size+'B'].join('\n');
      const costs=Array.from({length:5-d},(_,i)=>
        Math.max(0,Math.max(...loads.slice(i,i+d))+size-2));
      const min=Math.min(...costs);
      const result=verify(exportPlan(source),source);
      assert.equal(result.start,BigInt(costs.indexOf(min)));
      assert.equal(result.extra,BigInt(min));
    }
  }
});

test('altered certificates fail, including a valid answer for another ledger',()=>{
  const source='gpu 8B 1B\njob a 1 3 7B\nask 0 6 4 4B';
  const text=exportPlan(source);
  assert.deepEqual(verify(text,source.replaceAll('\n','\r\n')),{start:0n,extra:3n,count:3});
  assert.throws(()=>verify(text,source+'\n# other'),/differs/);
  assert.throws(()=>verify(text.slice(0,-3)));
  assert.throws(()=>verify(text.replace('{','{"start":"1",')),/canonical/);
  for(const edit of [
    c=>c.format='other',c=>c.ledger+='\njob z 8 9 9B',c=>c.ledger+='\ninvalid',
    c=>c.start='1',c=>c.start='00',c=>c.start=0,c=>c.extra='4',c=>c.extra='2',
    c=>c.extra='03',c=>c.extra=3,c=>c.intervals.pop(),c=>c.intervals.reverse(),
    c=>c.intervals.push(['6','0']),c=>c.intervals[0][0]='2',
    c=>c.intervals[1][1]='6',c=>c.intervals[0].push('0'),c=>c.unknown=true
  ]){
    const changed=JSON.parse(text);
    edit(changed);
    assert.throws(()=>verify(JSON.stringify(changed)),String(edit));
  }
});

test('30-digit horizon and a 10,000-job certificate',()=>{
  const until='9'.repeat(30);
  const source=['gpu 8B 2B','ask 0 '+until+' 2 3B',
    ...Array.from({length:10000},(_,i)=>'job j'+i+' '+2*i+' '+(2*i+1)+' 5B')].join('\n');
  assert.deepEqual(verify(exportPlan(source),source),{start:19999n,extra:0n,count:20000});
  const huge='gpu 1B 1B\nask 0 '+until+' 1 '+until+'TiB';
  assert.equal(verify(exportPlan(huge)).extra,BigInt(until)*1024n**4n-1n);
});
