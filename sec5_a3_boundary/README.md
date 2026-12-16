# Section 5 — The A(3) threshold fails on the boundary (cA3)  (`sec5_a3_boundary/`)

**What it does.** Conjecture A(k) predicts that a tournament is *k*-inducible (the majority of some *k* voters) exactly when its predictability α\* reaches the threshold (k+1)/(2k). This folder shows the k = 3 threshold α\* = 2/3 is **not** sufficient: it exhibits and certifies **cA3** — the code's **`ce1068`**, the Z₁₁ circulant tournament with connection set {1, 2, 3, 4, 6} (`allGraphs[[1068]]`) — which has exactly α\* = 2/3 yet is **not** 3-inducible (it needs 5 voters). It then isolates cA3 inside the regular n = 11 census and the full n = 10 census, and records the companion object cA6 (which needs 9 voters), plus the two boundary figures.

**Files.**

*cA3 structure & exact α\* = 2/3*
- `verify_ce1068.R` — independent end-to-end recompute of `allGraphs[[1068]]`: exact rational α\* = 2/3 with re-checked certificate; emits its inmask.
- `analyze_ce1068.R` — automorphism group, circulant connection set {1,2,3,4,6}, double-regularity, and the α\*=2/3 dual (obstacle) certificate.
- `inmask_alpha.R` — exact rational α\* for every tournament in an arbitrary inmasks file.

*cA3 is not 3-inducible — three independent methods*
- `reg11_realize3.py` — **CPLEX** k = 3 majority ILP (also drives the n = 11 census).
- `independent_realize3_cpsat.py` — OR-Tools **CP-SAT** (position-var encoding), hardcoded cA3, tests k = 3 and k = 5.
- `realize3_partition.c` — solver-free: enumerate all 11! backward masks, search for a 3-order partition of the 55 arcs.

*cA3 is 5-inducible; vertex-criticality*
- `realize_and_delete_ce1068.py` — CP-SAT: explicit 5-voter realization + 3-realizability of the (unique) n = 10 deletion.

*Regular n = 11 census (1,223 tournaments)*
- `reg11_alphastar.R` — exact rational α\* over all 1,223 regular n = 11 tournaments (distribution vs the 2/3 threshold).
- `reg11_realize3.py` — the k = 3 ILP applied across the census (CPLEX; see above).

*n = 10 census (9,733,056 tournaments → 1,013 counterexamples)*
- `n10_prefilter.R` — hereditary screen over the order-10 catalogue: keeps only tournaments whose ten 9-vertex subs are all 3-realizable (the minimal counterexample candidates), matching against the shipped `../data/n9_obstacle_keys.rds` (17,674 non-3-realizable n = 9 keys).
- `extract_gidx_inm.py` — builds the `.inm` / `.gidx` files the steps below consume, from `tournaments10.txt` + a sorted index list.
- `alpha_fast.c` — fast **float** α\* filter (GLPK master LP + C MAS DP) classifying α\* = 2/3 vs < 2/3.
- `batch_verify_alpha_n10.R` — exact rational confirmation that each survivor has α\* = 2/3.
- `n10_realize3.py` — **CPLEX** k = 3 ILP over a chunk, deciding 3-realizability.
- `cpsat_realize3_n10.py` — OR-Tools **CP-SAT** twin of the n = 10 3-realizability check.
- `characterize_n10_ce.R` — structural profile (|Aut|, regularity, self-converse, degree sequences) of the n = 10 counterexamples.

*cA6 — the 6-vs-9-voter dichotomy*
- `cert9.c` — decide existence of a 9-voter 2/3-certificate (CSP; cA6 needs 9 voters).
- `cA6_profiles.txt` — two profiles of cA6: a 9-voter profile of 8 types at the 2/3 threshold, and a majority-of-5 inducing profile (Appendix C.3 of the paper).
- `verify_cA6_profiles.py` — checks both profiles with the standard library only: they induce the same self-converse tournament, and in the 9-voter profile every arc has at least 6 of the 9 voters behind it.

*Counterexamples at every odd order (the circulant family theorem)*
- `circulant_bases.py` — the three orders the paper settles by computation, n = 21, 27, 45: for the triple of units given there it checks that every arc lies on a cyclic triangle, finds by depth-first search that the only orders with one backward arc on every cyclic triangle are the progressions of the three steps, and that no three progressions have pairwise disjoint backward sets (so the circulant is not 3-inducible). Standard library only, about two seconds.
- `circulant15.py` — the 15-vertex half: the 128 connection sets fall into 16 orbits under multiplication by units; `alpha_fast` gives α\* for one set per orbit, and exactly three orbits reach 2/3 (RT₁₅, RT₅[C₃], C₃[RT₅], the last two checked to be substitutions). Usage `python3 circulant15.py ./alpha_fast`, about 40 seconds.
- `regular15_example.py` — the non-circulant example on 15 vertices of Appendix D.2: builds $T_{15}$ from its three cyclic orders (u → v when the clockwise distances add up to 15), checks that it is regular, has no nontrivial module and is mapped onto its converse by the stated permutation, that the 45 orders reading the cyclic orders from each vertex make every arc backward exactly 15 times (α\* = 2/3), that its admissible orders are exactly these 45 (depth-first search as in `circulant_bases.py`), and that no three of them have pairwise disjoint backward sets (not 3-inducible). Standard library only, under a second.
- `circulant_five_voters.py` with `circulant_five_voters.txt` — the same three orders: five voters that induce each circulant (checked arc by arc), and that no six voters give every arc exactly 4 of 6 votes: such voters have exactly one backward arc on every cyclic triangle, so they are progressions (the admissible orders found by `circulant_bases.py`), and an integer program shows that no six progressions, repetition allowed and with no condition on the steps, do. Needs numpy and scipy, a few seconds.
- `circulant81_voter_minimum.py` — the fewest voters giving every arc exactly 2/3 of the votes (such voters are admissible, by the same count). On 81 vertices it shows that the admissible orders of the circulants of (1, 25, 55) and of (55, 7, 19), the lift of the 27-vertex circulant of (1, 7, 19), are exactly the progressions, and finds the least number of progressions: 9 on 27 vertices, 9 for (1, 25, 55) and 15 for the lift. Needs OR-Tools, about 25 seconds.

*Figures*
- `make_cA3_fig.R` — Figure 5 (`cA3.pdf`), the circulant drawing; self-checks the six-order 2/3-certificate.
- `make_paley7_fig.R` — panel (b) of the same figure (`Paley7.pdf`), Paley(7) drawn the same way; self-checks that the three progressions in the caption induce it.
- `make_reversal_cex_figs.R` — Figure D.2, the four n = 10 forced-arc reversal counterexamples.

**Dependencies.**
- **C** (`cc -O3`); GLPK for `alpha_fast.c` (links `-lglpk`). `cert9.c`, `realize3_partition.c`, `alpha_fast.c` are standalone (no shared include).
- **Python 3** with OR-Tools CP-SAT (`ortools`); IBM CPLEX (`cplex`) for the CPLEX scripts only.
- **R** with `igraph`, `lpSolve`, `rcdd`, `gmp`. The α\* scripts (`verify_ce1068.R`, `analyze_ce1068.R`, `inmask_alpha.R`, `reg11_alphastar.R`, `batch_verify_alpha_n10.R`) `source` the shared column-generation MAS oracle `alpha_star.R` and load the regular-tournament catalogue `regulartournaments11.RData`; several also write outputs under a `Paley23Decide/` directory. Ensure those inputs are reachable from your run directory.
- **CPLEX scripts here and their free-solver twins** (so a CPLEX-less user has a full path):
  `reg11_realize3.py` → `independent_realize3_cpsat.py`;
  `n10_realize3.py` → `cpsat_realize3_n10.py`.

Versions and installation are in the [top-level README](../README.md#environment).

**How to run.** Free solvers are shown as the default; the CPLEX alternative is noted inline.

```sh
# --- cA3 structure & exact alpha* = 2/3 ---
Rscript verify_ce1068.R                 # writes .../ce1068_inmask.txt
Rscript analyze_ce1068.R                # connection set {1,2,3,4,6}, dual cert
Rscript inmask_alpha.R Paley23Decide/ce1068_inmask.txt

# --- cA3 is NOT 3-inducible (three independent methods) ---
python3 independent_realize3_cpsat.py            # CP-SAT (free) — default
cc -O3 -o realize3_partition realize3_partition.c
./realize3_partition                             # solver-free confirmation
# CPLEX alternative (single-tournament inmask from verify_ce1068.R):
# python3 reg11_realize3.py Paley23Decide/ce1068_inmask.txt ce1068_realize3.csv

# --- cA3 is 5-inducible; vertex-criticality ---
python3 realize_and_delete_ce1068.py

# --- regular n = 11 census (1,223) ---
Rscript reg11_alphastar.R                        # all 1,223; optional: NMAX OUT.rds
# 3-realizability across the census (CPLEX): python3 reg11_realize3.py reg11_inmasks.txt reg11_realize3.txt

# --- n = 10 census (9,733,056 tournaments) ---
# the .inm/.gidx inputs below are built from McKay's order-10 catalogue (447 MB; fetch it once
# with `./get_data.sh n10` from the repo root -> ../data/mckay/tournaments10.txt):
#   Rscript n10_prefilter.R ../data/mckay/tournaments10.txt cand.idx 0   # hereditary screen -> candidate indices
#   sort -n cand.idx > cand.sorted
#   python3 extract_gidx_inm.py ../data/mckay/tournaments10.txt cand.sorted n10_ce   # -> n10_ce.inm, n10_ce.gidx
cc -O2 -o alpha_fast alpha_fast.c -I/opt/homebrew/include -L/opt/homebrew/lib -lglpk
./alpha_fast chunk00.inm                         # fast float filter: "idx MAS alpha"
Rscript batch_verify_alpha_n10.R n10_ce.inm n10_ce.gidx n10_ce_astar.txt   # exact 2/3 confirm
python3 cpsat_realize3_n10.py n10_ce.inm n10_ce.gidx        # CP-SAT (free) 3-realizability
# CPLEX alternative: python3 n10_realize3.py chunk00.tin chunk00.csv
Rscript characterize_n10_ce.R n10_ce.inm

# --- cA6: 9-voter certificate ---
cc -O3 -o cert9 cert9.c
./cert9 <n> < cA6_bits.txt                        # bitstrings = upper-triangle arc bits, one per line

# --- figures ---
Rscript make_cA3_fig.R                            # -> cA3.pdf (Figure 5)
Rscript make_reversal_cex_figs.R                  # -> ReversalCEX_{A,B,C,D}.pdf (Figure D.2)
```

**What to expect.** Timings are approximate (single core; none measured here).

- **cA3 structure (`verify_ce1068.R`, `analyze_ce1068.R`, `inmask_alpha.R`)** — a few seconds each (one n = 11 tournament; 2¹¹ DP oracle + exact `rcdd` LP). `verify_ce1068.R` prints `alpha* = 2/3 (0.6666666667) [rcdd status Optimal]`, `certificate re-check: ... TRUE`, `alpha* == 2/3 exactly ? TRUE`, and writes `ce1068_inmask.txt`. `analyze_ce1068.R` prints `|Aut|` (C₁₁), `has an 11-cycle automorphism (=> circulant): TRUE`, `circulant connection set S ... {1, 2, 3, 4, 6}`, `doubly-regular (all==3): TRUE`, and the dual-certificate support, saving `ce1068_analysis.rds`. `inmask_alpha.R` prints one `... alpha* = 2/3 (0.66667) ... [alpha* = 2/3]` line per input tournament.

- **Not-3-inducible, three methods** — `independent_realize3_cpsat.py`: seconds; prints `n=11, arcs=55 ... out-regular deg-5 tournament: OK`, then `k=3 (maj>=2): INFEASIBLE (proven)` and `k=5 (maj>=3): FEASIBLE`. `realize3_partition.c`: a few seconds (measured 1.4 s at `-O3`; it enumerates 11! = 39,916,800 orders, then searches for a partition, printing a two-phase progress line on stderr if either phase runs long); stderr `E=55` + back-count histogram, stdout `NO PARTITION EXISTS => ce1068 is NOT 3-realizable (third, solver-free confirmation).` CPLEX `reg11_realize3.py` on the single inmask returns `NOTREAL=1`.

- **cA3 − 0 and one-arc reversals of cA3 (`ca3_one_arc_reversals.py`)** — about 10 s; checks the appendix's three voters for cA3 − 0 (every margin 1), their completions to cA3 with an arc of step 1 or 3 reversed, that reversing an arc of step 2 leaves α* = 2/3 (exact Bob strategy) and a tournament that is not 3-inducible (CP-SAT), and that reversing an arc of step 4 or 6 gives α* < 2/3 (exact Alice strategy). Ends with `PASS`.
- **5-inducibility / vertex-criticality (`realize_and_delete_ce1068.py`)** — seconds; prints `(E) full n=11: 5-realizable = True  => McG = 5 (not 3, but 5)`, `verification: arcs with < 3 voters agreeing = 0`, and `(D) delete 1 vertex (n=10 ...): 3-realizable = True` → `VERTEX-CRITICAL for non-3-realizability`.

- **Regular n = 11 census (`reg11_alphastar.R`)** — order tens of minutes for all 1,223 (per-tournament exact α\*; the script prints its own `(…s/tourn)` rate and checkpoints an `.rds`); scales linearly with `NMAX`. Ends with the α\* distribution split into `< 2/3`, `== 2/3` (the boundary, containing cA3), `> 2/3`.

- **n = 10 census (heaviest)** — the full census is **9,733,056** tournaments. Runtime scales with the number of tournaments processed and with n (each engine does a 2ⁿ DP or a small ILP), and is meant to be **chunked/parallelised**. The long R stages (`n10_prefilter.R`, `batch_verify_alpha_n10.R`) print a progress line on stderr with a running ETA — a live counter on a terminal, one line every 15 s in a log; `PROGRESS=0` silences it.
  - `alpha_fast.c` is the cheap pre-filter (per-tournament sub-ms once MAS-rejected; MAS < ⌈2C/3⌉ ⇒ `alpha = -1`). Sweeping all 9.7M on one core is order **hours**; it emits `idx MAS alpha` per line.
  - `n10_realize3.py` (CPLEX) / `cpsat_realize3_n10.py` (CP-SAT) then decide 3-realizability on the survivors — a small ILP/CP each, so runtime tracks the survivor count (≈1,013 counterexamples); running one CPLEX ILP over all 9.7M single-threaded would be **CPU-days**. CPLEX prints `DONE ...: REAL=... NOTREAL=... INC=...`; CP-SAT prints per-line `k=3 CP-SAT -> INFEASIBLE` and `SUMMARY: N INFEASIBLE (not 3-real), M feasible/unknown (expect all INFEASIBLE)`.
  - `batch_verify_alpha_n10.R` (exact) and `characterize_n10_ce.R` run over the ~1,013 counterexamples: minutes to tens of minutes, scaling with line count. `batch_verify` prints `DONE ...: alpha*=2/3 exactly: N ; other: M (of T)`; `characterize` prints the |Aut| table, `regular ...: 0`, self-converse count, and the canonical first example.

- **cA6 (`cert9.c`)** — per-tournament CSP; runtime depends on the input list size (fast per line, with stderr progress every 1,000). Prints `Y <line>`/`N <line>` and a final `total N: cert9-SAT Y, UNSAT U` — a `Y` confirms a 9-voter 2/3-certificate exists.

- **Figures** — seconds each. `make_cA3_fig.R` prints `cA3 checks passed: tournament, regular (out-deg 5), all 55 arcs tight at 4/6 = 2/3` and `cA3.pdf written`. `make_reversal_cex_figs.R` prints one `ReversalCEX_X written; forced arc u -> v` line per case, writing four PDFs.

---

# The obstacle catalogues at n = 9

The obstacle catalogues at n = 9 (the 17,674 non-3-inducible tournaments, and the 254 that are
3-inducible but not with unit margin) are computed in
[`../appendices/obstacle_catalogue/`](../appendices/obstacle_catalogue/README.md), by exact enumeration
of every optimal-dual face, with a standard-library check of every class
(`verify_catalogue.py`) and the minimum covers.

---

# Facts moved here from the paper (Appendix C, 16 Dec 2026)

The paper states each of these in one line; the detail is kept here.

## The six orders of cA3's minimum 2/3-certificate

cA3 is the circulant on Z_11 with connection set {1, 2, 3, 4, 6}; in McKay's catalogue it is
`regulartournaments11` index 1068. Its minimum 2/3-certificate consists of the six orders below, each of
weight 1/6, each listing Z_11 in arithmetic progression of the stated step (residue labels, earliest
first). Every arc is backward in exactly 2 of them, as 2 · 55 = 110 = 2(16 + 19 + 20).

| step | order | backward arcs |
|---|---|---|
| 1 | (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9) | 16 |
| 1 | (4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3) | 16 |
| 2 | (7, 9, 0, 2, 4, 6, 8, 10, 1, 3, 5) | 19 |
| 2 | (8, 10, 1, 3, 5, 7, 9, 0, 2, 4, 6) | 19 |
| 3 | (2, 5, 8, 0, 3, 6, 9, 1, 4, 7, 10) | 20 |
| 3 | (3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 0) | 20 |

## Reversing one arc of cA3

Deleting the vertex 0 from the progressions of steps 1, 2 and 3 that start at 2, 8 and 6 gives the three
voters (2,3,4,5,6,7,8,9,10,1), (8,10,1,3,5,7,9,2,4,6) and (6,9,1,4,7,10,2,5,8,3), which induce cA3 − 0 with
every margin 1. For s = 1 and s = 3, putting 0 first in the voter of step s and back at its place in the
other two progressions gives three voters that induce cA3 with the arc 0 → s reversed; as cA3 is
circulant, reversing any arc of step 1 or 3 thus leaves a 3-inducible tournament. Reversing an arc of
step 2, 4 or 6 does not: the result is not 3-inducible, and only for step 2 does it keep α* = 2/3.

## The self-converse census at n = 11

Among all S_11 = 279,968 self-converse 11-vertex tournaments, exactly 1,548 are counterexamples to A(3)
(α* = 2/3 and not 3-inducible); 1,388 are vertex-critical, and the counterexample counts among
vertex-deletions are distributed {1: 32, 2: 120, 3: 7, 4: 1} among the rest. All but one are inducible
by 6 voters at the 2/3 threshold; the unique exception is cA6. Thirteen representative counterexamples
with certificates are in this directory.

cA6 has an integer-infeasible m = 6 at threshold 2/3; its minimum at the 2/3 threshold is 9 voters, of
8 types, one used twice (a 6- or 7-type certificate is likewise infeasible). Because cA6 is not 6-voter
2/3-inducible, the strike-a-voter shortcut does not apply to it (unlike cA3 and every other
counterexample in the census, whose majority-of-5 profiles come free from their 6-order certificates),
but cA6 is 5-inducible as well: `cA6_profiles.txt` gives a 9-voter profile and a majority-of-5 inducing
profile, and `verify_cA6_profiles.py` checks both.

## The regular census at n = 11

The exhaustive sweep of all R_11 = 1,223 regular tournaments finds exactly 49 with α* = 2/3, of which
48 are 3-inducible and exactly one, cA3, is not.

## The census at n = 10

The hereditary pre-filter discards the 2,804,603 ten-vertex tournaments that contain one of the 17,674
non-3-inducible nine-vertex tournaments. The inducibility ILP decides the remaining 6,928,453:
6,902,592 are 3-inducible and 25,861 are vertex-critical and not 3-inducible, and exactly 1,013 of these
have α* = 2/3, computed in exact rational arithmetic. Of the 1,013, 1,009 are rigid, none is regular, and
they have 90 distinct out-degree sequences. A rigid self-converse witness from McKay's catalogue and its
6-voter profile are in this directory.
