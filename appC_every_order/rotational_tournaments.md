# FAS = HS₃ on every rotational tournament

The written proof of the remark on rotational tournaments in the paper's appendix *Conjecture 2 at
every order, and the rotational tournaments*. The paper states the result and omits the proof for
length; the text below is the proof as it stood in the manuscript before that cut (15 Dec 2026).
There is nothing to run.

**Setting.** For a tournament $T$, $\mathrm{FAS}(T)$ is the minimum number of arcs backward in a
linear order of its vertices (the minimum size of a feedback arc set) and $\mathrm{HS}_3(T)$ the
minimum number of arcs meeting every directed 3-cycle; every feedback arc set meets every directed
3-cycle, so $\mathrm{HS}_3(T) \le \mathrm{FAS}(T)$.

**Rotational tournaments.** For odd $n = 2k-1 \ge 3$, the rotational tournament $RT_n$ has
vertex set $\mathbb{Z}_n$ and $x \to y$ if and only if $(y - x) \bmod n \in \{1, \dots, k-1\}$;
we call $(y-x) \bmod n$ the *span* of the arc $x \to y$. The order $0, 1, \dots, n-1$ leaves
exactly $\binom{k}{2} = (n^2-1)/8$ arcs backward (those $x \to y$ with $y < x$; recall $n = 2k-1$), so
$\mathrm{HS}_3(RT_n) \le \mathrm{FAS}(RT_n) \le \binom{k}{2}$.

**Lemma.** *Let $G$ be a triangle-free undirected graph, $M$ a maximal matching of $G$,
and $P_2(G)$ the number of non-adjacent pairs of vertices of $G$ with a common neighbour. Then
$e(G) \le P_2(G) + |M|$.*

*Proof.* We map the edges outside $M$ injectively to such pairs. Each edge $xy \notin M$ has a
matched end, say $x$, matched to $x' \ne y$; its *candidates* are the pairs $\{x', y\}$ obtained
this way, one or two of them, two exactly when both ends are matched. Such a pair is non-adjacent,
as $G$ is triangle-free, and has the common neighbour $x$. A pair $\{p, q\}$ is a candidate only for
the edges joining $q$ to the partner of $p$ or $p$ to the partner of $q$, so for at most two edges,
and for only one if it contains an unmatched vertex, which is the case of every candidate of an edge
with one unmatched end. For a set $S$ of edges outside $M$, with $S_1$ and $S_2$ those with one and
two candidates and $N(S)$ the set of their candidates, counting candidacies gives
$2|S_2| + |S_1| \le 2|N(S)| - |S_1|$, so $|S| \le |N(S)|$, and Hall's theorem (Hall 1935) gives the injection.
$\blacksquare$

**Theorem.** *For every odd $n = 2k - 1 \ge 3$,
$\mathrm{HS}_3(RT_n) = \mathrm{FAS}(RT_n) = \binom{k}{2} = (n^2-1)/8$.*

The value of $\mathrm{FAS}(RT_n)$ is due to Bermond (1972), and
Proposition 24 of Charon, Hudry and Woirgard (1996) also gives its optimal orders, the $n$ rotations of $0, 1, \dots, n-1$ (see also
Charon-Fournier et al. 1992); what is new here is the equality $\mathrm{HS}_3(RT_n) = \mathrm{FAS}(RT_n)$.

*Proof of the Theorem.* Let $H$ be a 3-cycle hitting set of $RT_n$; we show $|H| \ge \binom{k}{2}$. Write
$\bar x = x + k - 1$, and for $a \ne b$ in $\{1, \dots, k-1\}$ let $C_{ab} = C_{ba}$ be the directed
4-cycle $a \to b \to \bar a \to \bar b \to a$ when $a < b$; for $1 \le a \le k-1$ let $T_a$ be the
directed 3-cycle $a \to \bar a \to 0 \to a$. The spans of these arcs are $b - a$, $k - 1 + a - b$,
$b - a$, $k + a - b$, and $k - 1$, $k - a$, $a$, all in $\{1, \dots, k-1\}$. Every arc of $RT_n$
lies in exactly one of these $\binom{k-1}{2} + (k - 1) = \binom{k}{2}$ cycles: with
$L = \{1, \dots, k-1\}$ and $\bar L = \{\bar 1, \dots, \overline{k-1}\}$, the arc between $a < b$
in $L$ lies in $C_{ab}$, so does the arc between $\bar a$ and $\bar b$, the arc between $a \in L$
and $\bar b \in \bar L$ lies in $C_{ab}$ if $a \ne b$ and in $T_a$ if $a = b$, and the arcs at $0$
lie in the $T_a$.

Call a cycle *hit* if it contains an arc of $H$. Every $T_a$ is hit; let $G$ be the undirected graph on $L$
with an edge $ab$ for every 4-cycle $C_{ab}$ that is not hit. Counting $H$ cycle by cycle,
$$|H| = \binom{k}{2} - e(G) + E, \qquad E = \sum_{Z \text{ hit}} \big(|H \cap Z| - 1\big),$$
so it suffices to show $E \ge e(G)$. Let $ij$ be an edge of $G$, with $i < j$.

(i) The directed 3-cycles $i \to \bar i \to \bar j \to i$ and $j \to \bar j \to i \to j$ have two arcs
in $C_{ij}$, so $H$ contains the arcs $i \to \bar i$ of $T_i$ and $j \to \bar j$ of $T_j$.

(ii) The directed 3-cycle $j \to \bar i \to 0 \to j$ has its first arc in $C_{ij}$, so $H$ contains
$\bar i \to 0$ (in $T_i$) or $0 \to j$ (in $T_j$). With (i), $T_i$ or $T_j$ contains two arcs of $H$.

(iii) For each $m \in L \setminus \{i, j\}$ the two directed 3-cycles
$$\begin{array}{lll}
j \to \bar i \to m \to j, & \bar j \to i \to \bar m \to \bar j & \text{if } m < i,\\
i \to j \to \bar m \to i, & \bar i \to \bar j \to m \to \bar i & \text{if } i < m < j,\\
j \to \bar i \to \bar m \to j, & \bar j \to i \to m \to \bar j & \text{if } m > j
\end{array}$$
each have their first arc in $C_{ij}$, one of the other two in $C_{mi}$ and the last in $C_{mj}$ (the
spans are as above). So $H$ meets $C_{mi}$ or $C_{mj}$ in each, and the two arcs in $C_{mj}$ are
different, as are the two in $C_{mi}$.

By (iii), $G$ has no triangle $\{i, j, m\}$; and if $ij$ and $im$ are both edges of $G$, both
3-cycles of (iii) take their arc of $H$ from $C_{mj}$, which is therefore hit twice. So each of the
$P_2(G)$ non-adjacent pairs with a common neighbour in $G$ contributes at least $1$ to $E$, through
its own 4-cycle. By (ii), for a maximal matching $M$ of $G$ the $|M|$ disjoint edges contribute at
least $1$ each through distinct 3-cycles $T_a$. Hence $E \ge P_2(G) + |M| \ge e(G)$ by
the Lemma. $\blacksquare$

## References

Bermond J-C (1972) Ordres à distance minimum d'un tournoi et graphes partiels sans circuits
maximaux. *Mathématiques et Sciences Humaines* 37:5–25

Charon I, Hudry O, Woirgard F (1996) Ordres médians et ordres de Slater des tournois. *Mathématiques,
Informatique et Sciences Humaines* 133:23–56

Charon-Fournier I, Germa A, Hudry O (1992) Encadrement de l'indice de Slater d'un tournoi à l'aide
de ses scores. *Mathématiques, Informatique et Sciences Humaines* 118:53–68

Hall P (1935) On representatives of subsets. *Journal of the London Mathematical Society* 10(1):26–30. doi:10.1112/jlms/s1-10.37.26
