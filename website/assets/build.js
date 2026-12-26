"use strict";
const choice = document.getElementById("build-choice");
function showBuild() {
  const module = choice.value;
  const target = module === "LeanSolid.Core" ? "SharedMechanics" : module;
  document.getElementById("build-code").textContent =
    module === "LeanSolid" ? "lake build" : "lake build " + target;
  document.getElementById("import-code").textContent = "import " + module;
}
choice.addEventListener("change", showBuild);
window.addEventListener("pageshow", showBuild);
showBuild();
for (const button of document.querySelectorAll("#quickstart [data-copy]")) {
  const label = button.textContent;
  button.hidden = false;
  button.onclick = async () => {
    const text = document.getElementById(button.dataset.copy).textContent;
    try {
      await navigator.clipboard.writeText(text);
      button.textContent = "Copied";
      setTimeout(() => {button.textContent = label}, 1400);
    } catch {
      window.prompt("Copy this text", text);
    }
  };
}
