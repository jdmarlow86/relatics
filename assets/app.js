const documents = [
 {id:"charter",title:"Project Charter",category:"FOUNDATION",version:"0.1",description:"Purpose, scope, design principles, and research commitments.",file:"docs/charter.md",short:"The purpose and guiding vision behind the Relatica project."},
 {id:"foundations",title:"Unified Foundations",category:"FOUNDATION",version:"0.1",description:"The six element types and the co-fundamental E–R–T foundation.",file:"docs/foundations.md",short:"Entities, relations, and transformations as co-fundamental aspects."},
 {id:"grammar",title:"Grammar & Syntax",category:"LANGUAGE DESIGN",version:"0.1",description:"The first notation, operators, typing conventions, and expression rules.",file:"docs/grammar.md",short:"A first vocabulary for writing and reading Relatica expressions."},
 {id:"axioms",title:"Provisional Axioms",category:"FORMAL SYSTEM",version:"0.1",description:"Initial principles, their intended meanings, and open formalization work.",file:"docs/axioms.md",short:"Six candidate axioms to be refined, tested, and possibly revised."},
 {id:"configurations",title:"States & Configurations",category:"FORMAL SYSTEM",version:"0.1",description:"How systems are represented, compared, and transformed over time.",file:"docs/configurations.md",short:"Configurations, transitions, change, and evolving rules."},
 {id:"types",title:"Formal Type System",category:"FORMAL SYSTEM",version:"0.2",description:"Signatures, contexts, core sorts, typing judgments, and formation rules.",file:"docs/type-system.md",short:"The proposed mathematical rules that determine which Relatica expressions are well-typed."},
 {id:"composition",title:"Configuration Composition",category:"FORMAL SYSTEM",version:"0.3",description:"Typed, interface-dependent composition of unified configurations and its proposed algebraic laws.",file:"docs/composition.md",short:"How configurations combine, interact, and generate larger structures."},
 {id:"interface-evolution-tests",title:"Interface Evolution & Tests",category:"VALIDATION",version:"0.4",description:"Immutable interface versions, compatibility, migration, and finite composition test cases.",file:"docs/interface-evolution-tests.md",short:"Test explicit interfaces against disjoint, shared, conflicting, and invalid configurations."},
 {id:"reference-model",title:"Executable Reference Model",category:"IMPLEMENTATION",version:"0.1",description:"A finite graph prototype for typed, versioned, interface-dependent composition.",file:"docs/reference-model.md",short:"An executable model and tests for Relatica composition semantics."},
 {id:"explicit-machine",title:"Explicit Abstract Machine",category:"FORMAL SEMANTICS",version:"0.1",description:"Terminal states, continuation-based failure capture, determinism, and progress.",file:"docs/explicit-machine.md",short:"The executable machine model underlying Relatica expression evaluation."},
 {id:"simulation-theorem",title:"Evaluator Simulation Theorem",category:"FORMAL SEMANTICS",version:"0.1",description:"A cross-semantics relation, trace invariance theorem, adequacy argument, and proof obligations.",file:"docs/simulation-theorem.md",short:"The formal connection between small-step transitions and recursive evaluation."},
 {id:"evaluator-architecture",title:"Evaluator Architecture & Equivalence",category:"IMPLEMENTATION",version:"0.1",description:"The shared public evaluation result, execution strategies, and finite equivalence evidence.",file:"docs/evaluator-architecture.md",short:"How Relatica evaluators share an API and are tested for agreement."},
 {id:"roadmap",title:"Research Roadmap",category:"RESEARCH",version:"0.1",description:"Open questions, validation strategy, and the next development milestones.",file:"docs/roadmap.md",short:"A disciplined path from conceptual framework to testable mathematics."}
, {id:"theoretical-roadmap",title:"Theoretical Roadmap",category:"THEORETICAL RESEARCH",version:"0.1",description:"Long-horizon research directions for universal information relationships and cross-disciplinary mathematical and physical formalization.",file:"docs/theoretical-roadmap.md",short:"Accepted theoretical directions, including information relationships, special relativity, quantum mechanics, and general relativity."},
 {id:"graded-algebra",title:"Graded Algebra & Quotient Proofs",category:"FORMAL MATHEMATICS",version:"3.0",description:"Lean-checked graded convolution associativity and distributivity, with optional unital structure and a unital ring on the semantic quotient.",file:"docs/graded-algebra.md",short:"Completed associativity, distributivity, finite-support identity, quotient identity, and unital ring construction."}
];
const $ = s => document.querySelector(s);
const nav = $("#document-nav"), home = $("#home-view"), reader = $("#reader-view"), searchResults = $("#search-results");
let activeIndex = -1, cache = new Map(), searchTimer;

function renderMarkdownWithMath(markdown) {
  const codeBlocks = [];
  const mathBlocks = [];
  const inlineCode = [];

  // Keep fenced code untouched while protecting mathematics from Markdown parsing.
  markdown = markdown.replace(/(^|\n)(```[\s\S]*?```|~~~[\s\S]*?~~~)/g, (match) => {
    const token = `RELATICACODEBLOCK${codeBlocks.length}TOKEN`;
    codeBlocks.push(match.trim());
    return `\n${token}\n`;
  });

  // Protect inline code as well, so examples remain literal.
  markdown = markdown.replace(/`[^`\n]*`/g, (match) => {
    const token = `RELATICAINLINECODE${inlineCode.length}_END`;
    inlineCode.push(match);
    return token;
  });

  // Extract display math before Marked can interpret LaTeX underscores, asterisks, etc.
  markdown = markdown.replace(/\$\$([\s\S]+?)\$\$|\\\[([\s\S]+?)\\\]/g, (_, dollarMath, bracketMath) => {
    const token = `RELATICAMATHBLOCK${mathBlocks.length}TOKEN`;
    mathBlocks.push(`<div class="math-block">$${dollarMath ?? bracketMath}$</div>`);
    return `\n${token}\n`;
  });

  // Protect inline math using either \(...\) or $...$ delimiters.
  const inlineMath = [];
  markdown = markdown.replace(/\\\(([\s\S]+?)\\\)|(?<!\$)\$([^$\n]+)\$(?!\$)/g, (_, parenMath, dollarMath) => {
    const token = `RELATICAINLINEMATH${inlineMath.length}_END`;
    inlineMath.push(`<span class="math-inline">${parenMath ?? dollarMath}$</span>`);
    return token;
  });

  let html = marked.parse(markdown, { gfm: true, breaks: false });

  mathBlocks.forEach((value, i) => {
    // Replace the whole Markdown paragraph so the display-math block is not
    // nested inside an invalid <p>, which can prevent MathJax from processing it.
    html = html.replace(`<p>RELATICAMATHBLOCK${i}TOKEN</p>`, value);
    html = html.replace(`RELATICAMATHBLOCK${i}TOKEN`, value);
  });
  inlineMath.forEach((value, i) => {
    html = html.replace(`RELATICAINLINEMATH${i}_END`, value);
  });
  inlineCode.forEach((value, i) => {
    html = html.replace(`RELATICAINLINECODE${i}_END`, `<code>${escapeHtml(value.slice(1, -1))}</code>`);
  });
  codeBlocks.forEach((value, i) => {
    html = html.replace(`RELATICACODEBLOCK${i}TOKEN`, marked.parse(value));
  });

  return html;
}

function renderNavigation(){
 nav.innerHTML = documents.map((d,i)=>`<button class="doc-nav-link" data-doc="${i}"><span class="nav-number">${String(i+1).padStart(2,"0")}</span><span>${d.title}</span></button>`).join("");
 $("#doc-count").textContent = String(documents.length).padStart(2,"0");
 $("#document-cards").innerHTML = documents.map((d,i)=>`<button class="document-card" data-doc="${i}"><span class="doc-index">${String(i+1).padStart(2,"0")} / ${d.category}</span><span class="doc-arrow">↗</span><h3>${d.title}</h3><p>${d.short}</p></button>`).join("");
}
function setActive(i){activeIndex=i;document.querySelectorAll("[data-doc]").forEach(el=>el.classList.toggle("active",Number(el.dataset.doc)===i));}
function showHome(){activeIndex=-1;home.hidden=false;reader.hidden=true;searchResults.hidden=true;$("#crumb-current").textContent="Overview";document.querySelectorAll(".doc-nav-link").forEach(x=>x.classList.remove("active"));document.querySelector("[data-home]").classList.add("active");history.replaceState(null,"",location.pathname);}
async function loadDocument(i){
 if(i<0||i>=documents.length)return;const d=documents[i];setActive(i);home.hidden=true;searchResults.hidden=true;reader.hidden=false;
 $("#crumb-current").textContent=d.title;$("#doc-category").textContent=d.category;$("#doc-version").textContent="VERSION "+d.version;$("#doc-title").textContent=d.title;$("#doc-description").textContent=d.description;
 $("#markdown-body").innerHTML='<div class="loading-state">Loading document<span>…</span></div>';$("#toc").innerHTML="";$("#previous-doc").disabled=i===0;$("#next-doc").disabled=i===documents.length-1;
 $("#previous-doc").onclick=()=>loadDocument(i-1);$("#next-doc").onclick=()=>loadDocument(i+1);$("#source-link").href=d.file;history.replaceState(null,"","#"+d.id);document.querySelector("[data-home]").classList.remove("active");
 try{let md=cache.get(d.id);if(!md){const response=await fetch(d.file);if(!response.ok)throw new Error("Could not load "+d.file);md=await response.text();cache.set(d.id,md);}
 $("#markdown-body").innerHTML=window.marked?renderMarkdownWithMath(md):"<pre>"+md.replace(/[&<>]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;"}[c]))+"</pre>";buildToc();if(window.MathJax){try{if(MathJax.startup&&MathJax.startup.promise)await MathJax.startup.promise;const mathRoot=$("#markdown-body");if(MathJax.typesetPromise){MathJax.typesetClear([mathRoot]);await MathJax.typesetPromise([mathRoot]);}}catch(err){console.error("MathJax rendering failed:",err);}}
 }catch(err){$("#markdown-body").innerHTML='<div class="empty-search">The document could not be loaded. Open the <a href="'+d.file+'">Markdown source</a> in the repository.</div>';}
 $("#sidebar").classList.remove("open");$("#mobile-scrim").classList.remove("show");window.scrollTo({top:0,behavior:"smooth"});
}
function buildToc(){const headings=[...$("#markdown-body").querySelectorAll("h2,h3")];$("#toc").innerHTML=headings.map((h,i)=>{if(!h.id)h.id="section-"+i;return `<a class="${h.tagName==="H3"?"sub":""}" href="#${h.id}">${h.textContent}</a>`;}).join("");}
function openSearch(query){
 const q=query.trim().toLowerCase();if(!q){searchResults.hidden=true;home.hidden=activeIndex!==-1;reader.hidden=activeIndex===-1;return;}home.hidden=true;reader.hidden=true;searchResults.hidden=false;$("#crumb-current").textContent="Search";searchResults.innerHTML='<h1 class="search-heading">Search the library</h1><p class="search-sub">Searching document titles and content…</p>';
 Promise.all(documents.map(async(d,i)=>{let md=cache.get(d.id);if(!md){try{const r=await fetch(d.file);if(!r.ok)return null;md=await r.text();cache.set(d.id,md);}catch{return null;}}const hay=(d.title+" "+d.description+" "+md).toLowerCase();const pos=hay.indexOf(q);return pos>=0?{i,d,excerpt:md.replace(/[#*|_`]/g," ").slice(Math.max(0,pos-75),pos+180).replace(/\s+/g," ")}:null;})).then(results=>{const hits=results.filter(Boolean);$("#search-results").innerHTML='<h1 class="search-heading">Search results</h1><p class="search-sub">'+hits.length+' document'+(hits.length===1?"":"s")+' matching “'+escapeHtml(query)+'”</p>'+(hits.length?hits.map(h=>`<button class="search-result" data-doc="${h.i}"><span>${h.d.category}</span><strong>${h.d.title}</strong><p>${escapeHtml(h.excerpt)}…</p></button>`).join(""):'<div class="empty-search">No matches found. Try another term.</div>');});
}
function escapeHtml(s){return s.replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));}
document.addEventListener("click",e=>{const d=e.target.closest("[data-doc]");if(d)loadDocument(Number(d.dataset.doc));if(e.target.closest("[data-home]"))showHome();});
$("#start-reading").addEventListener("click",()=>loadDocument(0));$("#search").addEventListener("input",e=>{clearTimeout(searchTimer);const q=e.target.value;searchTimer=setTimeout(()=>openSearch(q),180);});
document.addEventListener("keydown",e=>{if(e.key==="/"&& !["INPUT","TEXTAREA"].includes(document.activeElement.tagName)){e.preventDefault();$("#search").focus();}if(e.key==="Escape"){$("#search").value="";openSearch("");$("#search").blur();}});
$("#mobile-menu").addEventListener("click",()=>{$("#sidebar").classList.toggle("open");$("#mobile-scrim").classList.toggle("show");});$("#mobile-scrim").addEventListener("click",()=>{$("#sidebar").classList.remove("open");$("#mobile-scrim").classList.remove("show");});
renderNavigation();const initial=location.hash.slice(1);const initialIndex=documents.findIndex(d=>d.id===initial);if(initialIndex>=0)loadDocument(initialIndex);else showHome();