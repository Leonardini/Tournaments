# Regenerates the T* figures (manuscript Counterexample cex:tstar / Figure fig:tstar) with the
# CURRENT manuscript labeling and FAS witness order (4,5,6,11,8,9,10,1,2,3,7) -- the old
# graph_with_HS/graph_with_FAS predate a relabeling.
#
# Since 15 Dec 2026 (Ararat: panel (a) "feels a bit cluttered") the tournament is drawn THROUGH
# ITS TWO MODULES: the orbits {4,5,6} and {8,9,10} are cyclic triangles and modules (every other
# vertex beats all three or none of each; checked below), so each sits on a shaded disc, and the
# arcs between a vertex and a module, which all point the same way, are drawn as ONE arc to the
# disc (three arcs), and the nine arcs between the modules as one arc between the discs.  That
# turns the 55 arcs of T* into 21 quotient arcs plus the 6 arcs inside the two triangles.  A
# highlighted arc that stands for several carries its multiplicity.  Both panels share one
# layout: the five single vertices and the two discs on a circle in the witness order, clockwise
# from the top, so the FAS panel's backward arcs read directly against the order.
#
# All claims are re-verified here, and the script stops on any failure: T* is regular, the two
# triples are cyclic triangles and modules, the witness order leaves exactly 17 arcs backward,
# the minimum 3-cycle hitting set has size 16 (solved exactly with lpSolve), and the hitting set
# drawn is bundle-consistent (all or none of each bundle), which Theorem thm:substitution's upper
# bound guarantees is possible at size 16 -- so it is imposed as a constraint, not hoped for.
library(igraph)
library(lpSolve)
# outputs are written to the working directory -- run this script from its own folder

source("tstar_voters.R")   # tstar_voters, majority_matrix
n = 11
M = majority_matrix(tstar_voters)
stopifnot(nrow(M) == n)
edges = NULL
for (i in 1:(n - 1)) for (j in (i + 1):n) {
  edges = rbind(edges, if (M[i, j] == 1) c(i, j) else c(j, i))
}
stopifnot(nrow(edges) == choose(n, 2))
g = graph_from_edgelist(edges, directed = TRUE)
stopifnot(all(degree(g, mode = "out") == 5))  # T* is regular
adj = matrix(FALSE, n, n); adj[edges] = TRUE

# the two modules: cyclic triangles, each beaten entirely or not at all by every other vertex
blocks = list(c(4, 5, 6), c(8, 9, 10))
for (B in blocks) {
  stopifnot(adj[B[1], B[2]], adj[B[2], B[3]], adj[B[3], B[1]])          # a cyclic triangle
  for (x in setdiff(1:n, B)) stopifnot(length(unique(adj[x, B])) == 1)  # a module
}
blockOf = rep(0, n)
for (b in seq_along(blocks)) blockOf[blocks[[b]]] = b

# FAS: backward set of the witness order
worder = c(4, 5, 6, 11, 8, 9, 10, 1, 2, 3, 7)
pos = match(1:n, worder)
backIdx = which(pos[edges[, 1]] > pos[edges[, 2]])
stopifnot(length(backIdx) == 17)
cat("FAS check: witness order leaves", length(backIdx), "arcs backward\n")

# Each arc's bundle: in-block arcs are their own bundle; a cross arc is bundled with the other
# arcs between the same two slots (a slot is a single vertex or a whole module).
slotOf = function(v) if (blockOf[v] > 0) paste0("B", blockOf[v]) else as.character(v)
inBlock = apply(edges, 1, function(e) blockOf[e[1]] > 0 && blockOf[e[1]] == blockOf[e[2]])
bundle = apply(edges, 1, function(e) paste(slotOf(e[1]), slotOf(e[2]), sep = "->"))
bundle[inBlock] = apply(edges[inBlock, , drop = FALSE], 1, paste, collapse = "->")
stopifnot(length(unique(bundle)) == 21 + 6)
# the witness order keeps each module consecutive, so its backward set is bundle-consistent
for (k in unique(bundle)) stopifnot(length(unique(which(bundle == k) %in% backIdx)) == 1)

# minimum 3-cycle hitting set, exact (lpSolve, binary), constrained to be bundle-consistent.
# Theorem thm:substitution's upper bound gives a bundle-consistent hitting set of size
# HS3(C3) + HS3(C3) + wHS3(Q) = 16, so the constrained optimum must still be 16.
rows = NULL
for (i in 1:(n - 2)) for (j in (i + 1):(n - 1)) for (k in (j + 1):n) {
  tri = c(i, j, k)
  sub = adj[tri, tri]
  if (all(rowSums(sub) == 1)) {  # cyclic triangle: each vertex beats exactly one
    row = rep(0, nrow(edges))
    for (a in 1:3) for (b in 1:3) if (sub[a, b]) {
      row[which(edges[, 1] == tri[a] & edges[, 2] == tri[b])] = 1
    }
    rows = rbind(rows, row)
  }
}
nTri = nrow(rows)
cat("cyclic triangles:", nTri, "\n")
cons = rows; dirs = rep(">=", nTri); rhs = rep(1, nTri)
for (k in unique(bundle)) {
  idx = which(bundle == k)
  for (t in seq_along(idx)[-1]) {
    row = rep(0, nrow(edges)); row[idx[1]] = 1; row[idx[t]] = -1
    cons = rbind(cons, row); dirs = c(dirs, "="); rhs = c(rhs, 0)
  }
}
solFree = lp("min", rep(1, nrow(edges)), rows, rep(">=", nTri), rep(1, nTri), all.bin = TRUE)
stopifnot(solFree$status == 0, abs(solFree$objval - 16) < 1e-9)
sol = lp("min", rep(1, nrow(edges)), cons, dirs, rhs, all.bin = TRUE)
stopifnot(sol$status == 0, abs(sol$objval - 16) < 1e-9)
hsIdx = which(sol$solution > 0.5)
stopifnot(length(hsIdx) == 16, all(rows %*% sol$solution >= 1 - 1e-9))
cat("HS check: minimum 3-cycle hitting set has", length(hsIdx), "arcs; bundle-consistent one found\n")

# shared layout: slots on a circle in the witness order, clockwise from the top
slots = list()
for (v in worder) {
  B = Filter(function(B) v %in% B, blocks)
  if (length(B) == 0) slots[[length(slots) + 1]] = v
  else if (v == B[[1]][1]) slots[[length(slots) + 1]] = B[[1]]
}
stopifnot(length(slots) == n - 2 * length(blocks))
rV = 0.065      # radius of a vertex
rD = 0.25       # radius of a module's disc
rBlock = 0.14   # radius of the triangle inside a disc
lay = matrix(0, n, 2)
slotCentre = matrix(0, length(slots), 2)
slotRadius = rep(rV, length(slots))
slotOfVertex = rep(0, n)
for (i in seq_along(slots)) {
  ang = pi / 2 - 2 * pi * (i - 1) / length(slots)
  centre = c(cos(ang), sin(ang))
  slotCentre[i, ] = centre
  S = slots[[i]]
  slotOfVertex[S] = i
  if (length(S) == 1) lay[S, ] = centre
  else {
    slotRadius[i] = rD
    for (t in 1:3) {
      a = ang + 2 * pi * (t - 1) / 3
      lay[S[t], ] = centre + rBlock * c(cos(a), sin(a))
    }
  }
}

# one representative arc per bundle, with its endpoints on the boundaries of its two slots
bundleArcs = list()
for (k in unique(bundle)) {
  idx = which(bundle == k)
  e = edges[idx[1], ]
  if (inBlock[idx[1]]) { p = lay[e[1], ]; q = lay[e[2], ]; rp = rV; rq = rV }
  else {
    sp = slotOfVertex[e[1]]; sq = slotOfVertex[e[2]]
    p = slotCentre[sp, ]; q = slotCentre[sq, ]; rp = slotRadius[sp]; rq = slotRadius[sq]
  }
  d = (q - p) / sqrt(sum((q - p)^2))
  bundleArcs[[k]] = list(key = k, idx = idx, from = p + rp * d, to = q - rq * d, dir = d, mult = length(idx))
}

# where a multiplicity label sits: fraction of the way along its arc, and the side (+1 left, -1 right
# of the arc's direction); the default is the midpoint, left.  Set per panel to keep labels clear
# of crossing arcs.
# the drawing's bounding box (every slot with its radius), plus a small pad; the PDF page has the
# same aspect ratio, so the drawing fills it with no blank margin
pad = 0.03
xlim = c(min(slotCentre[, 1] - slotRadius), max(slotCentre[, 1] + slotRadius)) + c(-pad, pad)
ylim = c(min(slotCentre[, 2] - slotRadius), max(slotCentre[, 2] + slotRadius)) + c(-pad, pad)

drawPanel = function(hi, hiCol, fname, labelAt = list()) {
  stopifnot(sum(sapply(bundleArcs, function(a) if (a$idx[1] %in% hi) a$mult else 0)) == length(hi))
  pdf(fname, width = 6, height = 6 * diff(ylim) / diff(xlim))
  par(mar = c(0, 0, 0, 0))
  plot.new(); plot.window(xlim = xlim, ylim = ylim, asp = 1)
  th = seq(0, 2 * pi, length.out = 120)
  for (i in which(slotRadius == rD)) {   # a shaded disc behind each triangle module
    polygon(slotCentre[i, 1] + rD * cos(th), slotCentre[i, 2] + rD * sin(th),
            col = "#EFE6D2", border = "#C9B58A")
  }
  for (pass in 1:2) for (a in bundleArcs) {  # plain arcs first, highlighted arcs on top
    isHi = a$idx[1] %in% hi
    if ((pass == 1) == isHi) next
    arrows(a$from[1], a$from[2], a$to[1], a$to[2], length = 0.08, angle = 22,
           lwd = if (isHi) 3.2 else 1, col = if (isHi) hiCol else "gray72")
    if (isHi && a$mult > 1) {            # the multiplicity of a highlighted bundle
      at = if (is.null(labelAt[[a$key]])) c(0.5, 1) else labelAt[[a$key]]
      mid = a$from + at[1] * (a$to - a$from)
      off = at[2] * 0.075 * c(-a$dir[2], a$dir[1])
      lab = paste0("×", a$mult)
      w = strwidth(lab, cex = 0.8) / 2 + 0.01; h = strheight(lab, cex = 0.8) / 2 + 0.01
      rect(mid[1] + off[1] - w, mid[2] + off[2] - h, mid[1] + off[1] + w, mid[2] + off[2] + h,
           col = "white", border = NA)
      text(mid[1] + off[1], mid[2] + off[2], lab, col = hiCol, cex = 0.8, font = 2)
    }
  }
  symbols(lay[, 1], lay[, 2], circles = rep(rV, n), inches = FALSE, add = TRUE,
          bg = "orange", fg = "gray30")
  text(lay[, 1], lay[, 2], labels = 1:n, col = "navy", cex = 0.85)
  dev.off()
  cat(fname, "written\n")
}

drawPanel(hsIdx, "blue", "Tstar_HS.pdf", labelAt = list("B1->B2" = c(0.15, 1)))
drawPanel(backIdx, "red", "Tstar_FAS.pdf", labelAt = list("1->B1" = c(0.25, 1), "2->B1" = c(0.25, -1)))
