const {entryPoints, imports} = globalThis.leanSolidModules
const graph = document.querySelector("#library-graph")
const picker = document.querySelector("#area-picker")
const details = document.querySelector("#area-details")
const source = "https://github.com/AI4Solid/LeanSolid/blob/main/"

const areaNames = {
  AnalyticalMechanics: "Analytical Mechanics", Anisotropic: "Anisotropic Elasticity",
  AntiPlane: "Anti-Plane Elasticity", Constitutive: "Constitutive Laws",
  ContinuumMechanics: "Continuum Mechanics", Elastostatics: "Elastostatics",
  Examples: "Examples", LinearElasticity: "Linear Elasticity", Math: "Mathematics",
  Plane: "Plane Elasticity", RigidBody: "Rigid-Body Mechanics"
}
const featured = {
  AnalyticalMechanics: [["Euler–Lagrange and Hamilton equations", "LeanSolid/AnalyticalMechanics/Theorems.lean#L21"]],
  ContinuumMechanics: [["Cauchy stress from the Piola map", "LeanSolid/ContinuumMechanics/BasedStatics.lean#L45"]],
  Elastostatics: [["Betti reciprocity", "LeanSolid/Elastostatics/Corollaries.lean#L29"]],
  RigidBody: [["Rotation by π and the half-turn", "LeanSolid/RigidBody/GraspingAxisymmetric.lean#L137"]]
}
const colors = ["#d3a5ff", "#f0ab87", "#ffd07c", "#80ccf4", "#79d9bb",
  "#a7cf75", "#f4dca1", "#6ad9dc", "#a3baff", "#ef9dc0", "#c1e3a4"]
const areaOf = module => module.split(".")[1]
const label = area => areaNames[area] ?? area
const modules = Object.keys(imports).sort()
const areas = [...new Set(entryPoints.map(areaOf))]
const nodes = new Map()
const links = new Map()

for (const module of modules) {
  const from = areaOf(module)
  for (const dependency of imports[module]) {
    const to = areaOf(dependency)
    if (from === to || !areas.includes(from) || !areas.includes(to)) continue
    const key = from + ":" + to
    if (!links.has(key)) links.set(key, {from, to, count: 0})
    links.get(key).count++
  }
}

function svg(tag, attributes, parent = graph) {
  const element = document.createElementNS("http://www.w3.org/2000/svg", tag)
  for (const [key, value] of Object.entries(attributes)) element.setAttribute(key, value)
  parent.append(element)
  return element
}

const marker = svg("marker", {
  id: "import-arrow", viewBox: "0 0 8 8", refX: 7, refY: 4,
  markerWidth: 5, markerHeight: 5, orient: "auto"
}, svg("defs", {}))
svg("path", {d: "M0 0 L8 4 L0 8 Z", fill: "#92c8b8"}, marker)
svg("ellipse", {cx: 380, cy: 301, rx: 241, ry: 226, class: "map-orbit"})
svg("ellipse", {cx: 380, cy: 301, rx: 158, ry: 145, class: "map-orbit"})

areas.forEach((area, index) => {
  const angle = 2 * Math.PI * index / areas.length - Math.PI / 2
  const radius = 10 + Math.min(10, Math.sqrt(modules.filter(module => areaOf(module) === area).length))
  nodes.set(area, {
    x: 380 + 241 * Math.cos(angle), y: 301 + 226 * Math.sin(angle), radius
  })
})

for (const link of links.values()) {
  const from = nodes.get(link.from)
  const to = nodes.get(link.to)
  const distance = Math.hypot(to.x - from.x, to.y - from.y)
  const dx = (to.x - from.x) / distance
  const dy = (to.y - from.y) / distance
  const x1 = from.x + dx * (from.radius + 4)
  const y1 = from.y + dy * (from.radius + 4)
  const x2 = to.x - dx * (to.radius + 7)
  const y2 = to.y - dy * (to.radius + 7)
  const curve = Math.min(42, distance / 5)
  link.element = svg("path", {
    d: `M ${x1} ${y1} Q ${(x1 + x2) / 2 - dy * curve} ${(y1 + y2) / 2 + dx * curve} ${x2} ${y2}`,
    class: "map-edge", "stroke-width": Math.min(4, 1 + Math.sqrt(link.count) / 2),
    "marker-end": "url(#import-arrow)", "aria-hidden": "true"
  })
}

svg("text", {x: 380, y: 310, "text-anchor": "middle", class: "map-center", "aria-hidden": "true"}).textContent = "LeanSolid"

areas.forEach((area, index) => {
  const node = nodes.get(area)
  node.element = svg("a", {
    href: "#module-details", class: "map-node", "aria-label": label(area)
  })
  node.element.addEventListener("click", event => {
    event.preventDefault()
    selectArea(area)
  })
  svg("circle", {cx: node.x, cy: node.y, r: 25, class: "node-hit"}, node.element)
  svg("circle", {
    cx: node.x, cy: node.y, r: node.radius, fill: colors[index % colors.length], class: "node-core"
  }, node.element)
  svg("text", {
    x: node.x, y: node.y + node.radius + 22, "text-anchor": "middle",
    "aria-hidden": "true"
  }, node.element).textContent = label(area)
  picker.add(new Option(label(area), area))
})

function appendList(parent, heading, items, collapsed = false) {
  if (!items.length) return
  const container = document.createElement(collapsed ? "details" : "section")
  const title = document.createElement(collapsed ? "summary" : "h3")
  title.textContent = heading
  const list = document.createElement("ul")
  for (const [name, url] of items) {
    const item = document.createElement("li")
    if (url) {
      const link = document.createElement("a")
      link.href = url
      link.textContent = name
      item.append(link)
    } else {
      item.textContent = name
    }
    list.append(item)
  }
  container.append(title, list)
  parent.append(container)
}

function selectArea(area) {
  picker.value = area
  const localModules = modules.filter(module => areaOf(module) === area)
  const dependencies = [...links.values()].filter(link => link.from === area)
  const dependents = [...links.values()].filter(link => link.to === area)
  const neighbors = new Set([area, ...dependencies.map(link => link.to), ...dependents.map(link => link.from)])

  for (const [key, node] of nodes) {
    node.element.classList.toggle("is-selected", key === area)
    node.element.classList.toggle("is-muted", !neighbors.has(key))
    if (key === area) node.element.setAttribute("aria-current", "true")
    else node.element.removeAttribute("aria-current")
  }
  for (const link of links.values()) {
    const active = link.from === area || link.to === area
    link.element.classList.toggle("is-active", active)
    link.element.classList.toggle("is-muted", !active)
  }

  document.querySelector("#area-title").textContent = label(area)
  document.querySelector("#area-summary").textContent = localModules.length === 1
    ? "1 Lean module" : `${localModules.length} Lean modules`
  details.replaceChildren()
  appendList(details, "Featured results", (featured[area] ?? []).map(([name, path]) => [name, source + path]))
  appendList(details, "Imports", dependencies.map(link => [`${label(link.to)} (${link.count})`]))
  appendList(details, "Imported by", dependents.map(link => [`${label(link.from)} (${link.count})`]))
  appendList(details, "Browse Lean modules", localModules.map(module => [
    module.replace(/^LeanSolid\./, ""), source + module.replaceAll(".", "/") + ".lean"
  ]), true)
}

picker.addEventListener("change", () => selectArea(picker.value))
selectArea(areas.includes("LinearElasticity") ? "LinearElasticity" : areas[0])
