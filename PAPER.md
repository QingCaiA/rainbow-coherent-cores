# A canonical obstruction to layered rainbow graphs with prescribed colour counts

QingCaiA · 13 December 2026 · Research preprint · [Formal index](CLAIMS.md) · [Prior work](PRIORITY.md) · [中文摘要](README.zh-CN.md)

## Abstract

A quota construction at scale $k^{5/4}$ imposes a layered structure. We characterize exactly which finite graphs occur as rainbow subgraphs of the **abstract** layered colourings. A local system of distinct representatives determines admissible first layers. Deleting any of them until stuck leaves the same largest obstructed set. A nonempty remainder gives the sharp order $k^{5/4}$ on graphs with a one-vertex feedback set. A directed propagation rule detects examples of unbounded size missed by all three earlier connector obstructions. Even after exempting all previously rejected targets, enforcing the new restriction simultaneously costs order $k^{5/4}$. We combine this test with two depths of triangle constraints and three earlier tests. The resulting finite index supplies upper bounds at seven separated scales. We prove equality on specified classes and give a diagnostic against equality in general.

## 1. Quantifiers and statements

All graphs in the paper are finite, simple and undirected. The target is fixed before $k$ grows. A vector $w\in\mathbb N^k$, zeros allowed, is legal at $n$ if its sum is $\binom n2$. A realization colours $K_n$ with the labelled colours and uses each $i$ on exactly $w_i$ edges. An embedding preserves edges and is injective on vertices. Extra edges do not matter. All target edges must have distinct colours, including across components. Write

$$
U_H(k,N)\iff \forall n\ge N\ \forall w\text{ legal at }n\ \exists c\text{ realizing }w
\text{ with no rainbow }H .
$$

The threshold $g(H,k)$ is the least such $N$, infinite if none exists. This is [Wu–Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). Lean counts both orientations of each edge in `mass` and uses `IsLeast`. All finite asymptotic orders below include existence of the least start. Our new structural questions refine the degeneracy-two problem.

**Theorem A.** The deletion procedure of `2 has a unique terminal set $K(H)$. It is empty exactly when the graph has a rainbow layered representation. Every prior connector obstruction of [the saturation-transfer paper](https://github.com/QingCaiA/rainbow-saturation-transfer/tree/b0b1ec68631e34c128ccfb1891faa8371075d03b) implies $K(H)\ne\varnothing$. There is one realization of every legal vector at $k\ge65536$, $n\ge Ck^{5/4}$, in which every rainbow subgraph has empty terminal set, with $C=3\cdot1024^2$. Consequently

$$
K(H)\ne\varnothing\quad\Longrightarrow\quad g(H,k)\le (C+1)k^{5/4}.
$$

For $|V(H)|\ge2$, if deleting some vertex leaves a forest, this gives $g(H,k)=\Theta_H(k^{5/4})$ whenever $K(H)\ne\varnothing$. On a cone over a tree with at least five vertices in total, the nonempty and empty cases are equivalent to orders $k^{5/4}$ and $k^{4/3}$ respectively.

**Theorem B.** There is an infinite family $H_n$, $n\ge2$, with a one-vertex feedback set and $K(H_n)\ne\varnothing$ for which the previous three connector tests all fail to find an obstruction, even allowing an arbitrary choice of root. The threshold of enforcing $K(H)=\varnothing$ simultaneously on all rainbow subgraphs is $\Theta(k^{5/4})$. The same is true if only targets passing the previous tests must comply.

**Theorem C.** For every fixed cyclic target the first failure index $r$ of `5 gives $g(H,k)=O_H(f_r(k))$. A lower bound at step $i$ forces every earlier test to pass. If step $i$ itself fails, then $r=i$ and $g(H,k)=\Theta_H(f_i(k))$. Equality holds at the computed index for all graphs of degeneracy at most two with $m\ge5$ vertices and $2m-3$ edges. For cyclic graphs admitting a one-vertex feedback set, $r=3$ iff $K(H)\ne\varnothing$, with equality of orders in that case. The index makes no completeness assertion outside the proved ranges.

## 2. The local optimization and its exact meaning

A **layered** colouring has integer levels $\ell_x\ge0$, left or right types, a private primary label $p_x$, an auxiliary label $d_x$ and a common label $j_i$ at each level. Labels may coincide. An edge joining different levels uses the primary label of the earlier endpoint. Within a level two left vertices use one of their primaries, a left $x$ and right $y$ use $p_x$ or $d_y$, and two right vertices use $j_i$. The colouring is symmetric. A trace on $H$ requires a colouring of all pairs satisfying these rules, injective on the unordered edges of $H$. There are no quotas in this definition.

In a current nonempty vertex set $T$, choose a nonempty $B\subseteq T$ and declare any subset of $B$ right. The front consists of the edges of $H[T]$ meeting $B$. Use mutually distinct formal symbols $P_x,D_x,J$. Give each front edge its list.

| Edge position | Allowed symbols |
|---|---|
| $x\in B$ to $T\setminus B$ | $P_x$ |
| Both left inside $B$ | $P_x,P_y$ |
| Left $x$, right $y$ inside $B$ | $P_x,D_y$ |
| Both right inside $B$ | $J$ |

The block can be deleted if **some** choice of types gives
$$
\forall A\subseteq\text{front},\qquad |A|\le\left|\bigcup_{e\in A} L_e\right|.
$$
Thus a negative certificate on a nonempty $T$ requires, for every candidate block and every assignment of types, some violating collection of edges. This is a finite max–min condition with zero as the cutoff. For each fixed block and assignment, [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) replaces subset search with ordinary bipartite matching. No integrality conjecture is required. The total search can still be exponential.

**Lemma 1 (restriction).** If $B$ can be deleted from $T$ and $U\subseteq T$ meets $B$, then $B\cap U$ can be deleted from $U$.

*Proof.* Restrict the types and the matching. A surviving edge touching $B$ has exactly the same list, since membership in the first block is unchanged for both endpoints. This retains injectivity. ∎

Call a nonempty set locked if no block can be deleted from it. Define $K(H)$ as the union of the locked sets, empty if there are none. A legal deletion cannot touch any locked set by Lemma 1, so it leaves the union unchanged. If the union is nonempty and a block could be deleted inside it, one vertex of that block would belong to a locked subset, again contradicting Lemma 1. Therefore the union itself is locked when nonempty. At a terminal position the entire remainder is locked or empty. Since every move removes vertices, this proves uniqueness and termination. An order on vertices in the code only enumerates unordered edges once.

**Lemma 2 (representation).** $K(H)=\varnothing$ iff $H$ has a trace.

*Proof.* Given a trace, take any nonempty $T$ and select its earliest occupied level as $B$. For each front edge choose a formal symbol whose evaluation is its actual colour, evaluating $J$ at this level. Two edges choosing the same symbol would have the same colour. Hence these symbols are distinct, even when evaluation itself is noninjective. No $T$ is locked.

Conversely, after a legal move the remainder still has empty union. Induct on the number of remaining vertices. Give $B$ level zero and shift all old levels up one. Use a disjoint copy of the formal alphabet for this move. Assign the matched symbols on the front and choose any legal symbol for each remaining pair meeting $B$, in a symmetric fashion. The old realization on the complement retains its alphabet. New edges are distinct by matching and cannot collide with old edges. This constructs the full trace. The empty case is vacuous. ∎

This equivalence is for the specified relaxation. An abstract trace need not be obtainable with a given vector, a prescribed number of colours or specified layer sizes. Confusing these two existences would reverse a quantifier in the original problem.

## 3. Transfer to exact quota thresholds

We isolate the inherited inputs, all included in the kernel replay.

1. [Layers.construct](Rainbow/Layers.lean) realizes each legal vector in a layered colouring under the numerical hypotheses of Theorem A. The integer scale is the least $t$ with $64k\le t^4$. A base is built with $t^2$ groups of size $3t^3$ and then extended by monochromatic stars. The arithmetic and allocations are from the earlier tree-cone proof. No new quota packing is needed here.
2. [Canopy.lower](Rainbow/Root.lean) gives a constant $L>0$ for each fixed tree cone $B$ such that eventually every legal start $N$ for $B$ satisfies $k^{5/4}<LN$. [The completion lemma](Rainbow/Forest84.lean) embeds every simple graph with a one-vertex feedback set on at least two vertices in such a cone on the same vertices. In graph terms one may connect the components of the remaining forest and add the missing spokes.
3. [The old cone decision](Rainbow/Decision.lean) gives two possible orders at size at least five. Its lower branch satisfies a path obstruction that prevents every layered rainbow copy by [obstruction_free](Rainbow/Restriction.lean).

Pull the host levels and labels back through any rainbow embedding. Lemma 2 gives an empty core. Thus one colouring works for all targets simultaneously. Taking the ceiling of the bound on $n$ adds at most one scale unit. A start for $H\subseteq B$ is also a start for $B$, since any rainbow $B$ would contain $H$. Input 2 gives the matching lower bound. On the cones of input 3, an empty core would provide an actual layered host on the finite target set by Lemma 2. That excludes the lower branch. Conversely the upper branch cannot coexist with the $O(k^{5/4})$ bound. This proves the cone equivalence. For the same reason every earlier obstruction excluding all layered hosts forces a nonempty core. See [Threshold88](Rainbow/Threshold88.lean).

## 4. Propagation at arbitrary distance

Fix a root $a$ and call $x$ visible if adjacent to $a$. An outside vertex is different from $a$ and nonadjacent to it. An arm at an outside vertex $z$ consists of visible $x,u,v$, with $zx,xu,xv$ present and $u\ne v$. In simple graphs this gives a visible three-vertex path with middle $x$. An outside vertex is heavy if it has two vertex-disjoint such paths.

The three old obstructions are an outside vertex attached to the centres of three disjoint visible three-vertex paths, an outside vertex attached to the centres of two disjoint visible five-vertex paths, and a vertex of degree at least two in the graph on heavy vertices for the same root. All paths refer to specified edges, without inducedness requirements.

**Local inputs.** In a trace, every heavy vertex $h$ is right, precedes $a$, and any edge from $h$ to another outside vertex avoids $p_h,d_h$. An edge between adjacent heavy vertices is coloured by their common layer mark. Whenever $z$ precedes $a$, its edge to an arm centre $x$ uses $p_z$ or $d_z$. These are [View.full and heavy_edge](Rainbow/Propagation84.lean) and [View.budget](Rainbow/Early84.lean). The earlier proof uses the fact that two disjoint visible three-vertex paths cannot both be late. An early centre has already used its primary on the spoke. If right it has also exhausted the two possibilities for its visible path edges. This forces the connector payments.

**Lemma 3.** Let $z,w$ be adjacent outside vertices. If $z$ is right and $zw$ avoids $p_z,d_z$, then $\ell_w\le\ell_z$. The edge uses $p_w$, or $w$ is right in the same layer and it uses their common mark.

*Proof.* A later $w$ would use $p_z$. An earlier $w$ uses $p_w$. In the same layer a left $w$ has only $p_w$ available, while a right $w$ gives the mark. ∎

Define directed signals along actual edges by the following least closure, using the same root throughout.

* Start $z\to w$ when $z$ and a neighbour $h$ are heavy and $w\ne h$ is outside.
* Given $y\to z$, a heavy neighbour $h\ne y$ of $z$ and one arm at $z$, send $z\to w$ to every outside neighbour $w\notin\{y,h\}$.

**Lemma 4.** Every signal $z\to w$ forces $c(zw)=p_w$ and $\ell_w<\ell_a$. Thus a signal ending at a heavy vertex or two signals from distinct sources ending at the same vertex rule out a trace.

*Proof.* At a start, $zh$ already uses the mark of $z$, so Lemma 3 forces $p_w$. For the inductive step the incoming edge has spent $p_z$, and $z$ precedes $a$. Apply Lemma 3 from $h$ toward $z$. The primary alternative is spent, so $z$ is right and $zh$ spends its layer mark. The arm must now use $d_z$. Every allowed outgoing edge is different from these three edges, so Lemma 3 forces the receiving primary and the level cannot increase. At a heavy terminal the primary is forbidden. At a double arrival two different edges would share one primary. ∎

**A family missed by the previous tests.** Start with a path $z_0,\ldots,z_n$, $n\ge2$. Attach a pendant $h_i$ to each $z_i$. Give each $h_i$ and each endpoint $z_0,z_n$ two arms. Give each interior $z_i$ one arm. All arms have fresh vertices. Add one vertex $a$ adjacent precisely to the arm vertices. The drawing suppresses the spokes to $a$.

![A relay with three spine edges](relay.svg)

Deleting $a$ leaves a tree. The heavy edge $h_0z_0$ starts a signal down the path. Every interior vertex passes it onward using $h_i$ and its arm. Arrival at $z_n$ is impossible. This applies for arbitrary $n$, and Theorem A supplies the exact order.

To check all old tests, first change the root to any $b\ne a$. Every edge of its neighbourhood must meet $a$, since the graph off $a$ is a forest. There cannot be two disjoint three-vertex paths there. For root $a$, the visible graph is a disjoint union of three-vertex paths. There are no five-vertex paths and no outside vertex sees three centres. The heavy vertices are precisely the $h_i$ and the two path endpoints. They induce a matching and isolated vertices since $n\ge2$. The Lean proof uses only the necessary implications in this check. It labels a connector by $7i+1$ with even $i$ on the path and odd $i$ at the pendant, and uses offsets $1,2,3$ and $4,5,6$ for the two possible arms. The vertex set need not be an initial interval. The size lower bound $n+2$ suffices to certify unboundedness. No claim is made about a minimum witness or the shortest possible derivation.

**Simultaneous sharpness.** Let $A(k)$ be the least start requiring a realization in which every rainbow subgraph has empty core. Optionally exempt all graphs triggering an old test at some root. Theorem A supplies the upper bound in either convention. In the weaker convention the graph $H_2$ still cannot occur, by the preceding proof. Every such start therefore bounds $g(H_2,k)$ from above. The lower bound for this one fixed graph proves Theorem B. The code [Enforce and sharp](Rainbow/Sharp88.lean) quantifies the target after the realization and allows all finite sets in one universe, including the natural-number family.

## 5. A finite index across seven scales

First form a graph $D$ on the target. A vertex is forced if there is no single incident edge in every triangle through it. A vertex on no triangle is unforced. Put $xy$ in $D$ exactly if both ends are forced and $xy$ is in a triangle. Let $D'$ retain just the edges of $D$ whose ends **both have degree at least two in $D$**. This deletes leaves in one simultaneous step. Vertices of degree zero do not affect the tests.

Use the first **failed** row in the next table. The last row is an unconditional stopping rule for cyclic graphs.

| $i$ | $f_i(k)$ | Condition to continue |
|---|---|---|
| 0 | $k$ | Every set of $m\ge2$ vertices spanning at least $2m-3$ edges has a universal vertex within that set |
| 1 | $k^{8/7}$ | $D'$ has at most one edge |
| 2 | $k^{6/5}$ | $D$ has at most one edge |
| 3 | $k^{5/4}$ | $K(H)=\varnothing$ |
| 4 | $(k^4/\ln k)^{1/3}$ | Some $Q$ meets every cycle, every vertex has at most one neighbour in $Q$, and there is at most one edge inside $Q$ globally |
| 5 | $k^{4/3}$ | A single set $R$ satisfies the three inequalities below on every nonempty vertex set |
| 6 | $\sqrt{k^3/\ln k}$ | Stop |

For a sample of size $m$ with $r$ marked vertices, $e$ edges and $u$ marked-marked edges, the inequalities are $e-u\le m$, $u\le\max(0,r-1)$ and $e+r+1\le2m$. Checking induced samples suffices because each left-hand edge count is monotone when edges are added with vertices and marks fixed. The marks and cycle transversal in separate rows need not coincide.

**Two triangle tests.** At scale $k^{6/5}$, [the first nested realization](Rainbow/Upper78.lean) has a set $Y$, an outside mark $p_x$ and a colour $j$. Every rainbow triangle through an outside $x$ uses $p_x$ on an incident edge. In a rainbow copy there is at most one such incident edge, so every forced vertex is in $Y$. Every edge of a rainbow triangle with both ends in $Y$ uses $j$. This proves the test on $D$.

At scale $k^{8/7}$, the [second nested realization](Rainbow/Orders86.lean) retains the outside rule. On triangular edges within $Y$, an end $x$ outside a second set $Z$ requires colour $q_x$, and an edge with both ends in $Z$ requires $j$. A vertex incident to two different $D$-edges cannot be outside $Z$, since both edges would spend $q_x$. Thus every $D'$-edge uses $j$. This proves the test on $D'$ and gives $g(H,k)\le1001k^{8/7}$ when it fails, for all positive $k$. In particular a triangle of three forced vertices suffices, with no chain or disjointness hypothesis. These implications concern arbitrary targets. The two allocations and the orders of the chain examples are inherited. See [Triangle88](Rainbow/Triangle88.lean), [Double88](Rainbow/Double88.lean) and [Applications88](Rainbow/Applications88.lean).

**Other rows.** Row 0 uses the saturated-subset consequence of the nested ordering in [Cone.noncone](Rainbow/Forcing.lean), which gives $2k$. Row 3 is Theorem A. Row 4 is the [global feedback test](Rainbow/Ceiling77.lean), with bound $131 f_4$ eventually. Row 5 is the [single marking test](Rainbow/Orders80.lean), with bound $49153 f_5$ for $k\ge4096$. The cyclic upper bound in row 6 uses the [cut plan](Rainbow/Upper.lean) and [realization](Rainbow/Realize.lean), with $801 f_6$ eventually. Each row may choose its own realization for the same vector.

**Proof of Theorem C.** The rows have strictly increasing asymptotic orders. In Lean, fixed natural multiples are separated using fifth and seventh powers, comparisons at powers 35 and 20, $k/(\ln k)^4\to\infty$, and the cubed and squared scale identities. In particular $f_4$ and $f_5$ are separated by a logarithm. The first failure gives the upper bound. If a fixed lower comparison holds for every qualifying start eventually at $f_i$, then an earlier failure would bound the least start by a constant times a smaller function, a contradiction. With failure at $i$ the lower and upper comparisons apply to that same least start. See [seven_floor and seven_exact](Rainbow/Seven88.lean).

For the saturated class the old [maximum-edge classification](Rainbow/Blocks.lean) makes row 0 exact when there is no universal vertex. With one, the graph is a tree cone. In the $5/4$ branch Theorem A forces failure at row 3. In the $4/3$ branch row 5 must fail, since the marking inequalities imply $e\le m+\lfloor m/2\rfloor-1$ whereas a 2-tree has $2m-3$ edges and $m\ge5$. In either branch the known lower bound excludes all earlier failures. The one-vertex feedback case follows directly from Theorem A and the first-failure rule.

## 6. Calibration and limits

The original six-step order `score` omits the row on $D'$. The seventh-scale correction `grade` was added after the [six-triangle result](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) became public. The old rule and its observed loss are retained. [retained](Rainbow/Seven88.lean) proves that any exact answer from the first rule stays exact. Indeed an order at least $k^{6/5}$ rules out failure at the inserted step. A linear answer caused by row 0 is unchanged.

[The finite experiments](verification/examples.json) are diagnostics, independent of Lean. They compare seven known scales and distinguish two failure modes. The six-step envelope is too high on the six-triangle chain. The revised envelope still overshoots the known linear order of the eight-vertex three-pole graph from [the defect theorem](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3). See the [test ledger](README.zh-CN.md). The comparison uses the prior authors' exact results and the script's output. We do not promote these computed classifications to new theorems.

Finding an empty core certifies a trace. It supplies no arbitrary-quota construction or matching adversarial vector. The general exact classification, which additional scales exist, and the exact order for the three-diamond example remain open here. A concrete next lower-bound question is the triangle with a private triangle at each of its vertices. The universal hub-triangle bound applies to that structure. We have no matching lower proof.

[Sources, contributions and licences](NOTICE.md) · [Novelty review](PRIORITY.md) · [Verification transcript](verification/check.txt)
