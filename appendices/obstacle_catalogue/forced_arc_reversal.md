# Forced-arc reversal: the lemma, the dichotomy at $n \le 9$ and its failure at $n = 10$

Moved here from Appendix D of *Tournaments not inducible by three voters* on 16 Dec 2026; the paper
states the three facts in one sentence (Section 6, the unit-margin boundary). Notation as in the paper:
a profile *induces* a tournament $T$ when $T$ is its majority tournament, and an arc has *margin* the
number of voters for it minus the number against it.

We call an arc of a 3-inducible tournament **forced** if every 3-voter inducing profile makes it
unanimous.

**Lemma (forced arcs gain three 3-cycles).** *Let $e = (u \to v)$ be a forced arc of a 3-inducible
tournament $T$, and let $P = \{w : u \to w \to v\}$. Then reversing $e$ creates $|P| \ge 3$ cyclic
triangles.*

*Proof.* Every inducing profile is unanimous on $e$; we choose one, $(\pi_1, \pi_2, \pi_3)$, that
minimizes $d_1 + d_2 + d_3$, where $d_i$ is the number of vertices between $u$ and $v$ in $\pi_i$. Each
$d_i$ is positive: if $u$ and $v$ were adjacent in $\pi_i$, exchanging them would give an inducing
profile that is not unanimous on $e$. Let $f_i$ be the vertex just after $u$ in $\pi_i$. Exchanging $u$
and $f_i$ lowers $d_i$, so the new profile does not induce $T$; as it differs only on the pair
$\{u, f_i\}$, the majority on that pair changes, so $u \to f_i$ and exactly one other voter ranks $f_i$
before $u$. That voter also ranks $f_i$ before $v$, and so does $\pi_i$, so $f_i \to v$ and $f_i \in P$.
Likewise the vertex $l_i$ just before $v$ in $\pi_i$ lies in $P$, and exactly one other voter ranks
$l_i$ after $v$.

For $x \in P$, let $a(x)$ and $c(x)$ be the numbers of voters that rank $x$ before $u$ and after $v$,
so that $3 - a(x) - c(x)$ voters rank $x$ between $u$ and $v$. Every $f_i$ has $a(f_i) = 1$ and every
$l_i$ has $c(l_i) = 1$. Suppose that $|P| \le 2$. The three vertices $f_i$ are not all equal, since a
common one would have $a = 0$, so $P = \{x, y\}$ and both $x$ and $y$ occur among the $f_i$; likewise
both occur among the $l_i$. Then $a = c = 1$ for both, so each of $x$ and $y$ lies between $u$ and $v$
in a single voter, whereas each of the three voters has its $f_i$ there. Hence $|P| \ge 3$. $\square$

**Theorem (forced-arc reversal; computational).** *Let $T$ be a tournament on at most 9 vertices that
is 3-inducible but not with all margins exactly 1 (such $T$ exist only at $n = 9$: the 254; the class
is empty for $n \le 8$, verified exhaustively). Then reversing any forced arc yields a non-3-inducible
tournament.* All 244 instances: 240 tournaments carry exactly one forced arc and 2 carry a forced pair,
contributing $2 \times 2 = 4$. Forcing is necessary: among the 102 arcs that are unanimous in some
inducing profile and at margin 1 in another, 48 reversals remain 3-inducible. The test is the
inducibility ILP of the paper's Appendix A with the margin of one arc pinned to 3 (or to 1 for
avoidability), decided by CP-SAT;
`../reversal_check.c` is the solver-free check.

**Counterexample (forced-arc reversal fails at $n = 10$).** Exactly 4 tournaments on 10 vertices are
3-inducible with a forced arc whose reversal remains 3-inducible, refuting the extension of the theorem
beyond $n = 9$. This is the least such order. In each case the forced arc gains exactly $g = 3$ directed
3-cycles upon reversal, the minimum possible by the lemma, so every inducing profile of the reversed
tournament has margin 1 on the reversed arc. The four tournaments and their witnesses are in
`../../sec5_a3_boundary/` (`make_reversal_cex_figs.R` draws them).
