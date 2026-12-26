// Run with Playwright installed. No live website or external requests needed.
const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const path = require("node:path");
(async()=>{
  const browser = await chromium.launch({channel:process.env.BROWSER_CHANNEL || "msedge",headless:true,timeout:20000});
  try {
    const page = await browser.newPage();
    page.setDefaultTimeout(8000);
    await page.addInitScript(()=>Object.defineProperty(navigator,"clipboard",{
      value:{writeText:async text=>{window.copied=text}}
    }));
    const errors=[];
    page.on("pageerror",e=>errors.push(e.message));
    await page.route("**/*",route=>{
      const u=new URL(route.request().url());
      if (u.origin!=="https://example.test") return route.abort();
      const file=path.join(__dirname,"../website",u.pathname.endsWith("/")?u.pathname+"index.html":u.pathname);
      return route.fulfill({path:file});
    });
    const base="https://example.test/TheoremExplorer/";
    const home="https://example.test/";
    await page.goto(home);
    const choices=await page.locator("#build-choice option").evaluateAll(items=>items.map(x=>x.value));
    assert.ok(choices.includes("LeanSolid.Classical.Ericksen1955"));
    for (const name of choices) {
      await page.selectOption("#build-choice",name);
      const target=name==="LeanSolid.Core"?"SharedMechanics":name;
      assert.equal(await page.textContent("#build-code"),name==="LeanSolid"?"lake build":"lake build "+target);
      await page.click("[data-copy=import-code]");
      assert.equal(await page.evaluate(()=>window.copied),"import "+name);
    }
    for (const library of ["core","papers","main"]) {
      const link=page.locator('.library-counts a[href*="library='+library+'"]');
      const count=await link.evaluate(a=>a.closest("tr").cells[2].textContent);
      await link.click();
      await page.waitForSelector(".row");
      assert.equal(await page.inputValue("#pkg"),library);
      assert.equal(await page.textContent("#count"),count+" results");
      await page.goto(home);
    }
    await page.goto(base);
    await page.waitForSelector(".row",{timeout:15000});
    const q=page.locator("#q");
    const title=()=>page.locator("#detail h2").innerText();
    assert.equal(await title(),"Betti reciprocity");
    await q.fill("J-integral");
    assert.match(await title(),/closed contour/);
    await q.fill("proof:LeanSolid.Elastostatics.betti_of_pairwise_symmetry");
    assert.ok(await page.locator(".row").count()>0);
    await page.click("#clear");
    await page.getByText("Copy Lean",{exact:true}).click();
    assert.match(await page.evaluate(()=>window.copied),/import LeanSolid.Elastostatics.Corollaries/);
    await page.locator(".relations a").filter({hasText:"betti_of_pairwise_symmetry"}).first().click();
    await page.waitForFunction(()=>document.querySelector("article h2").textContent==="betti_of_pairwise_symmetry");
    await q.fill("混合边界");
    assert.match(await title(),/mixed boundary/i);
    await q.fill("density of smooth functions on Lipschitz domains");
    assert.match(await title(),/Smooth density/);
    await page.getByText("Find callers",{exact:true}).click();
    assert.match(await title(),/Betti reciprocity with mixed/);
    await page.selectOption("#pkg","core");
    assert.equal(await page.locator(".row").count(),0);
    await page.click("#clear");
    await page.check("#private");
    assert.equal(await page.textContent("#count"),(await page.innerText("#stats")).split(" ")[0]+" results");
    await q.fill("_private.");
    assert.equal(await page.getByText("Copy Lean",{exact:true}).count(),0);
    await page.setViewportSize({width:375,height:812});
    await page.goto(home);
    await page.selectOption("#build-choice","LeanSolid.Classical.Ericksen1955");
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    await page.goto(base+"#LeanSolid.PDEAtlas.Lipschitz.betti_mixed_by_density");
    await page.waitForSelector("a[href*='lipschitz_mixed_density']");
    assert.match(await title(),/Betti reciprocity with mixed/);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    await page.unroute("**/*");
    const offline=require("node:url").pathToFileURL(path.join(__dirname,"../.lake/TheoremExplorer.html"));
    await page.goto(offline.href);
    await page.waitForSelector(".row");
    await q.fill("诺特定理");
    assert.match(await title(),/Noether/);
    await page.click("#clear");
    await page.selectOption("#pkg","papers");
    await page.reload();
    await page.waitForSelector(".row");
    assert.equal(await page.inputValue("#pkg"),"papers");
    assert.deepEqual(errors,[]);
    console.log("Explorer browser checks passed");
  } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});

