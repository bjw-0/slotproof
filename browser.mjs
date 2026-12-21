// Run only the local single-file app. The runner installs tools in a scratch directory.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {dirname,join} from 'node:path';
import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {chromium} from 'playwright-core';
import shell from '@sparticuz/chromium';

const browser=await chromium.launch({
  executablePath:process.env.CHROME_BIN || await shell.executablePath(),
  headless:true
});
async function exercise(width){
  const page=await browser.newPage({viewport:{width,height:930},offline:true});
  page.setDefaultTimeout(4000);
  const errors=[];
  page.on('pageerror',error=>errors.push(error.message));
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
  await page.goto(pathToFileURL(process.argv[2]).href);
  const field=name=>page.getByRole('textbox',{name,exact:true});
  const button=name=>page.getByRole('button',{name});
  const text=id=>page.locator('#'+id).innerText();
  const layout=async()=>assert.ok(await page.evaluate(
    ()=>document.documentElement.scrollWidth<=innerWidth),'horizontal overflow at '+width);
  await layout();
  const graph=page.getByRole('img',{name:'Existing and proposed memory use over time'});
  assert.ok(await graph.evaluate(canvas=>{
    const {width,height}=canvas;
    const pixels=canvas.getContext('2d').getImageData(0,0,width,height).data;
    return canvas.clientWidth>0 && new Set(new Uint32Array(pixels.buffer)).size>3;
  }));
  const save=button('Download certificate');
  async function checkDownload(){
    const pending=page.waitForEvent('download');
    await save.click();
    const download=await pending;
    assert.equal(download.suggestedFilename(),'slotproof.json');
    const file=await download.path();
    const original=file+'.txt';
    writeFileSync(original,await field('Reservation ledger').inputValue());
    const cli=join(dirname(process.argv[2]),'verify.mjs');
    const run=()=>spawnSync(process.execPath,[cli,file,original],{encoding:'utf8'});
    const result=run();
    assert.equal(result.status,0,result.stderr);
    assert.match(result.stdout,/Original matches/);
    const altered=JSON.parse(readFileSync(file,'utf8'));
    altered.extra=String(BigInt(altered.extra)+1n);
    writeFileSync(file,JSON.stringify(altered));
    assert.equal(run().status,1);
  }
  await checkDownload();
  const second=field('Try a start time in seconds');
  await second.fill('25');
  await second.press('Enter');
  assert.match(await text('finding'),/42 s/);
  await page.click('#jobcount');
  await page.waitForSelector('#active div');
  assert.match(await text('active'),/eval/);
  await second.fill('60');
  assert.ok(await page.isHidden('#jobs'));
  assert.match(await text('finding'),/Press Inspect/);
  await second.press('Enter');
  assert.match(await text('finding'),/Fits/);
  await page.press('#challenge summary','Enter');
  assert.equal(await page.getByRole('status').count(),2);
  const start=field('Start (s)'),extra=field('Extra capacity (bytes)');
  async function verify(s,b){
    await start.fill(s);
    await extra.fill(b);
    assert.equal(await text('badge'),'Edited');
    assert.match(await text('verdict'),/Edited/);
    assert.ok(await save.isDisabled());
    await extra.press('Enter');
    return text('verdict');
  }
  assert.match(await verify('25','0'),/42 s/);
  assert.match(await verify('61','0'),/earlier start/);
  assert.match(await verify('60','0'),/Verified/);
  assert.match(await verify('00','0'),/digits/);
  await button('One byte over').click();
  assert.match(await text('verdict'),/One byte less fails/);
  assert.match(await verify('0','2097153'),/One byte less already works/);
  assert.ok(await save.isDisabled());
  await button('Restore answer').click();
  await checkDownload();
  assert.equal(await text('badge'),'Verified');
  const ledger=field('Reservation ledger');
  async function schedule(source){
    await ledger.fill(source);
    assert.ok(await page.isHidden('#report'));
    assert.equal(await page.textContent('#status'),'Edited');
    await ledger.press('Tab');
    assert.ok(await button('Check schedule').evaluate(el=>el===document.activeElement));
    await page.keyboard.press('Enter');
  }
  await schedule('bad');
  assert.equal(await page.textContent('#status'),'Invalid ledger');
  assert.ok(await page.isHidden('#verdict'));
  await button('Exact handoff').click();
  assert.match(await text('verdict'),/Verified/);
  await schedule('gpu 11B 4B\nask 0 9 1 1B');
  assert.match(await page.textContent('#exact'),/8 B allocatable/);
  await schedule('gpu 8B 1B\nask 0 '+'9'.repeat(30)+' 1 1B');
  await second.fill('9'.repeat(29));
  await second.press('Enter');
  assert.match(await text('finding'),/Fits/);
  await layout();
  assert.deepEqual(errors,[]);
  await page.close();
  console.log('Chromium passed at',width,'px');
}
try{
  for(const width of [320,390,1340])await exercise(width);
}finally{
  await browser.close();
}
