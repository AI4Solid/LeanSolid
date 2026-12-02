const sourceDetails = document.getElementById("lean-source");
const sourcePreview = document.getElementById("source-preview");
const sourceStatus = document.getElementById("source-status");
let sourceRequested = false;

sourceDetails.addEventListener("toggle", async () => {
  if (!sourceDetails.open || sourceRequested) return;

  sourceRequested = true;
  sourceStatus.hidden = false;
  sourceStatus.textContent = "Loading Lean source…";
  try {
    const response = await fetch("JIntegralDemo.lean");
    if (!response.ok) throw new Error("Could not load Lean source");
    sourcePreview.firstElementChild.textContent = await response.text();
    sourcePreview.hidden = false;
    sourceStatus.hidden = true;
  } catch {
    sourceStatus.textContent = "The preview could not load. Use the download link below to open the file.";
    sourceRequested = false;
  }
});
