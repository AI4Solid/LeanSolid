"use strict";
const $ = id => document.getElementById(id);
const repo = "https://github.com/AI4Solid/LeanSolid/blob/main/";
const byName = new Map(), users = new Map();
const home = "LeanSolid.Elastostatics.betti";
const aliases = new Map(Object.entries({
  "应力":"stress","应变":"strain","位移":"displacement","弹性":"elastic",
  "散度":"divergence","互等":"betti","诺特":"noether","夹杂":"inclusion",
  "刚体":"rigidbody","能量":"energy","变分":"variation","平衡":"equilibrium",
  "哈密顿":"hamilton","各向同性":"isotropic","边界":"boundary","迹算子":"trace"
}));
let hits = [], limit = 40, current;
const lower = s => s.normalize("NFKC").toLowerCase();
const fmt = n => n.toLocaleString("en-US");
function add(parent, tag, text, cls) {
  const el = document.createElement(tag);
  el.textContent = text;
  if (cls) el.className = cls;
  parent.append(el);
  return el;
}
function link(parent, text, url, cls) {
  const el = add(parent,"a",text,cls);
  el.href = url;
  return el;
}
const hash = n => "#" + encodeURIComponent(n);
const short = x => x.name.split(".").at(-1);
function copy(parent,label,text) {
  const b = add(parent,"button",label);
  b.onclick = async () => {
    try { await navigator.clipboard.writeText(text); b.textContent = "Copied"; }
    catch { window.prompt("Copy this text",text); }
    setTimeout(()=> b.textContent=label,1600);
  };
}
function refs(title, names) {
  const p = $("detail");
  add(p,"h3",title + " · " + names.length);
  if (!names.length) return add(p,"small","No direct references in this catalog.");
  const box = add(p,"div","","relations");
  for (const n of names) link(box,n,hash(n));
}
function display(x) {
  current = x;
  const p = $("detail");
  p.replaceChildren();
  if (!x) {
    if (/j[\s_-]*(integral|积分|zero)|closed contour/i.test($("q").value)) {
      add(p,"div","Standalone example · outside the library index","label");
      add(p,"h2","J-integral on a closed contour");
      add(p,"p","The demo assumes a C¹ closed path in a convex open planar region, a globally C² displacement and Lamé equilibrium in the region.");
      link(p,"Open the J-integral walkthrough ↗",location.protocol==="file:"?
        "https://ai4solid.github.io/LeanSolid/Demos/":"../Demos/");
      return;
    }
    add(p,"h2","No matching declarations");
    add(p,"p","Try a shorter phrase, a Lean name, or reset the filters.");
    return;
  }
  document.title = (x.title || short(x)) + " | Theorem Explorer";
  add(p,"div",[x.library,x.kind,x.private?"private":"public"].join(" · "),"label");
  add(p,"h2",x.title || short(x));
  add(p,"code",x.name);
  if (x.doc) add(p,"p",x.doc);
  if (x.scope) add(p,"p","Scope notes · " + x.scope,"scope");
  add(p,"h3","Lean type");
  add(p,"pre",x.type);
  if (x.type.includes("⋯")) add(p,"small","Some terms are elided. Inspect the source for details.");
  const tools = add(p,"div","","tools");
  copy(tools,"Copy name",x.name);
  copy(tools,"Copy link",location.href.split("#")[0] + hash(x.name));
  const find = add(tools,"button","Find callers");
  find.onclick=()=>{reset(); $("q").value="uses:"+x.name; filter()};
  link(tools,"Source on main ↗",repo + x.source + "#L" + x.line);
  add(p,"small",x.source + " · line " + x.line + " · main may differ from this snapshot");
  add(p,"h3","Reuse");
  if (x.private) add(p,"p","Private to its defining module. Follow the callers below to find a public entry point.");
  else {
    if (x.package==="adapter") link(p,"Build the pinned boundary adapter and set LEAN_PATH first ↗",repo+"docs/BoundaryIntegration.md");
    const code = "import "+x.module+"\n\n#check "+x.name+"\n#print axioms "+x.name;
    add(p,"pre",code,"example");
    const buttons = add(p,"div","","tools");
    copy(buttons,"Copy Lean",code);
    if (x.package==="core") link(buttons,"Lake client example ↗",repo+"examples/ExplorerClient/UseBetti.lean");
  }
  add(p,"h3","Transitive axioms");
  add(p,"code",x.axioms.join(" · ") || "None");
  refs("In the statement",x.signature);
  if (x.body!==null) refs(x.kind==="theorem"?"In the proof":"In the definition",x.body);
  refs("Used by",users.get(x.name) || []);
  add(p,"small","Direct references among indexed declarations only. Generated helpers and external libraries are excluded.");
}
function renderList() {
  $("results").replaceChildren();
  $("count").textContent = fmt(hits.length)+" results";
  for (const x of hits.slice(0,limit)) {
    const a = link($("results"), x.title || short(x), hash(x.name), "row"+(current===x?" active":""));
    if (current===x) a.setAttribute("aria-current","true");
    add(a,"small",x.module.replace(/^LeanSolid\./,"")+" · "+x.library+" · "+(x.private?"private ": "")+x.kind);
  }
  $("more").hidden = hits.length<=limit;
}
function search(target) {
  const query=lower($("q").value.trim());
  const match=query.match(/^(uses|type|proof):(.+)$/);
  const words=query.split(/\s+/).filter(w=>w && !["the","of","a","in","on","for","how","to","prove"].includes(w));
  const scores=[];
  for (const x of byName.values()) {
    if (x.private && !$("private").checked) continue;
    const group=$("pkg").value;
    if (group==="main" ? x.pkg==="adapter" : group && x.pkg!==group) continue;
    if (["area","kind"].some(k=>$(k).value && $(k).value!==x[k])) continue;
    const exact=lower(x.name)===query || lower(short(x))===query;
    if (match) {
      if (match[1]==="proof" && x.kind!=="theorem") continue;
      const [,mode,name]=match;
      const refs=mode==="type"?x.signature:mode==="proof"?(x.body||[]):[...x.signature,...(x.body||[])];
      if (!refs.some(n=>lower(n)===name.trim())) continue;
    } else if (!exact && !words.every(w=>x.text.includes(w) || (aliases.has(w) && x.text.includes(aliases.get(w))))) continue;
    let score=exact?1000:x.name===home?18:x.title?15:x.doc?2:0;
    for (const w of words) score+=lower(short(x)).includes(w)?10:x.head.includes(w)?6:0;
    scores.push([score,x]);
  }
  hits=scores.sort((a,b)=>b[0]-a[0]).map(pair=>pair[1]);
  limit=40;
  display(target || hits[0]);
  renderList();
  document.querySelector("aside").scrollTop=0;
}
function reset() {
  for (const k of ["q","kind","area","pkg"]) $(k).value="";
  $("private").checked=false;
}
function filter() {
  const url = new URL(location.href);
  url.hash="";
  for (const [key, value] of Object.entries({q:$("q").value, library:$("pkg").value,
      kind:$("kind").value, area:$("area").value, private:$("private").checked?"1":""})) {
    if (value) url.searchParams.set(key,value);
    else url.searchParams.delete(key);
  }
  history.replaceState(null,"",url);
  search();
}
function route() {
  const params=new URLSearchParams(location.search);
  $("q").value=params.get("q") || "";
  for (const id of ["pkg","kind","area"]) {
    $(id).value=params.get(id==="pkg" ? "library" : id) || "";
    if ($(id).selectedIndex<0) $(id).value="";
  }
  $("private").checked=params.get("private")==="1";
  let id;
  try { id=decodeURIComponent(location.hash.slice(1)); } catch { id=""; }
  const x=byName.get(id);
  search(x);
  if (x && !hits.includes(x)) {
    reset(); $("private").checked=x.private;
    search(x);
  }
  if (x && !hits.slice(0,limit).includes(x)) {
    hits=[x,...hits.filter(y=>y!==x)];
    renderList();
  }
  if (id && !x) $("count").textContent="Unknown link · showing search results";
  if (x && matchMedia("(max-width:760px)").matches) $("detail").scrollIntoView();
}
async function init() {
  const response=await fetch("theorems.json");
  if (!response.ok) throw Error(response.statusText);
  const data=await response.json();
  const groups=new Set();
  for (const x of data.entries) {
    x.area=x.module.split(".")[1]; groups.add(x.area);
    x.library=x.package==="adapter" ? "PDEAtlas adapter" : window.leanSolidLibraries[x.module];
    if (!x.library) throw Error("Unknown library for "+x.module);
    x.pkg=x.package==="adapter" ? "adapter" : x.library==="SharedMechanics" ? "core" : "papers";
    x.head=lower([x.name,x.title,x.keywords,x.module].join(" "));
    x.text=x.head+" "+lower([x.doc,x.type,x.scope,...x.signature].join(" "));
    byName.set(x.name,x);
    for (const n of new Set([...x.signature,...(x.body || [])])) {
      if (!users.has(n)) users.set(n,[]);
      users.get(n).push(x.name);
    }
  }
  for (const a of [...groups].sort()) $("area").add(new Option(a,a));
  $("stats").textContent=fmt(byName.size)+" declarations · "+fmt(data.entries.filter(x=>x.kind==="theorem").length)+" theorems · including private";
  $("version").textContent=data.toolchain+" · Mathlib "+data.mathlib.slice(0,12)+" · Snapshot "+data.sourceHash.slice(0,12);
  $("q").oninput=filter;
  for (const k of ["kind","area","pkg","private"]) $(k).onchange=filter;
  $("clear").onclick=()=>{reset();filter()};
  $("more").onclick=()=>{limit+=40;renderList()};
  for (const b of document.querySelectorAll("#topics button")) b.onclick=()=>{reset();$("q").value=b.textContent;filter()};
  window.onhashchange=route;
  document.addEventListener("keydown",e=>{
    if (e.key==="/" && !e.ctrlKey && !e.metaKey && document.activeElement!==$("q")) {
      e.preventDefault(); $("q").focus();
    }
  });
  route();
}
init().catch(e=>{
  $("count").textContent="Index unavailable";
  $("detail").textContent="Serve the website directory over HTTP to load the JSON index. "+e.message;
});
