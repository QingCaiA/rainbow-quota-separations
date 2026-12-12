# Four edges separate rainbow quota thresholds

**QingCaiA, 13 December 2026** · Mathematics and formalization with OpenAI Codex · [中文摘要](README.zh-CN.md) · [Theorem index](CLAIMS.md)

## 1. Setting and results

For a fixed finite simple graph $F$ and $k\ge1$, let $g(F,k)$ be the least $N$ with the following property. For every $n\ge N$ and every ordered vector of nonnegative integers with $\sum_{i=1}^k w_i=\binom n2$, there is an edge colouring of $K_n$ having $w_i$ edges of colour $i$ for each $i$ and no rainbow copy of $F$. If no such integer exists the value is infinity. A copy may have extra host edges. All edges of the copy must have mutually distinct colours. There is no properness condition. This is [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606v1#page=2). The order problem for degeneracy two appears on [slide 31 of Yan's 2023 seminar](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31).

We give a linear upper bound using an ordered deletion condition, and a matching lower bound of order $k^{4/3}$ for books of at least three pages with arbitrary fixed tree attachments. They yield the following separation.

**Theorem 1.** For each integer $t\ge1$ there are connected graphs $H_t\subset G_t$ on the same $8+t$ vertices, differing by four edges. All five graphs in an explicit sequence restoring those edges have degeneracy two and satisfy `Split`. Their maximum number of common neighbours of adjacent vertices is $t+2$, achieved by the same induced book. Nevertheless

$$
 g(H_t,k)=\Theta_t(k^{4/3}),\qquad g(G_t,k)=\Theta_t(k).
$$

There exists an integer $C_t>0$ such that, eventually in $k$,

$$
 k\,g(G_t,k)^3<C_t\,g(H_t,k)^3.
$$

One fixed consecutive pair $P\subset Q$ in the sequence satisfies $k\,g(Q,k)^{12}<C_t\,g(P,k)^{12}$ for arbitrarily large $k$. The fixed-pair assertion only concerns an unbounded set of colour counts. We do not identify a fourth asymptotic order.

![The pair for t = 1. Green edges belong to the same induced three-page book in both graphs. The dashed edges are the four differences.](pair.svg)

**Construction.** Start with triangle $012$. Add vertices $3,4,5,6,7$ on the respective edges $01,03,13,02,26$. Each new vertex is joined to both endpoints. Add $t$ more vertices on $02$. This gives $G_t$. Remove $13,34,35,67$ to get $H_t$. Labels start at zero. The order of restoration from $H_t$ is the order just listed.

## 2. Paying for unequal rows

We give the details of the arithmetic used for the colouring. A row of length $m_x$ consists of $b$ common positions and $a_x=m_x-b$ internal positions. Suppose $b>0$ and $0\le a_x\le b$. Prescribe any nonnegative integer quotas of total $\sum_x m_x$, with at most as many positive quotas as rows.

**Lemma 2.** All rows can be filled exactly, using at most two labels in each row and a single primary label on all its internal positions.

*Proof.* Induct on the number of rows. If any remain, take a shortest and a longest, of lengths $u$ and $v$. Some quota is at least $u$ by averaging over the live labels.

* With fewer live labels than rows, pay the shortest row entirely with such a quota.
* With equally many, if some positive quota is less than $u$, exhaust it on the shortest row and complete that row with a quota at least $u$.
* Otherwise all live quotas are at least $u$. Some is at most $v$ by averaging in the other direction. Exhaust it on the longest row. If it falls short, some other live label exists, since a sole live label would have to pay at least $v$. The other label can pay the difference because $v\le 2b\le2u$.

In each case the remaining quotas have the correct total and no more live labels than remaining rows. A row's smaller share is at most $b$. Place it entirely in the common positions. The other share pays every internal position and the rest of the common positions. A single-label row has a zero smaller share. The empty instance has zero total. This proves the lemma. [Unequal](Rainbow/Unequal.lean) and [RowShares](Rainbow/RowShares.lean)

The choice of which row to fill is independent of the order assigned to its vertices. This permits a fixed order on the clique despite the adaptive selection of rows.

## 3. A sufficient condition for linear order

Recall the [two-forest condition](https://github.com/QingCaiA/rainbow-degeneracy-two/blob/a07deded2c46a91e369bf4df8b7b286421236b9c/Rainbow/Nine.lean#L11) called `Split`. Partition the vertices into two induced forests $L,R$, with at most two neighbours in $R$ for each vertex of $L$. Only the first side has a degree restriction across the cut. This usage of `Split` differs from the conventional clique and independent set partition.

In `OrderedSplit` require two induced forests and the following deletion property. For each nonempty $T\subseteq L$, some $x\in T$ has at most one neighbour in $T$ and at most two in $T\cup R$. Singletons give the old degree constraint. [Criteria](Rainbow/Criteria.lean) and [Ordered](Rainbow/Ordered.lean)

**Theorem 3.** If $n\ge\max(2,2k-1)$, every admissible quota vector has a realization in which every rainbow subgraph satisfies `OrderedSplit`. Hence each fixed graph failing this condition has linear order.

*Proof.* Use ordered cliques $A,B$ of sizes $k,b=n-k$. We have $b\ge1$ and $k-1\le b$. Inside $B$, colour all edges from a vertex to its later neighbours with a single label. To pay the bills in order, keep the total $\binom{k}{2}+kb$ in reserve. Each bill is at most $b$, so the total still available is at least $k$ times the bill. A label with enough remaining quota exists. This step uses [Book.pay](Rainbow/Payments.lean).

For each $x\in A$ put its edges to later vertices of $A$ and all its edges to $B$ in one row. The row has $a_x\le k-1$ internal and $b$ common positions. The remaining quotas sum to the lengths of these $k$ rows. Lemma 2 fills them. Each edge is paid once, and the earlier endpoint determines the label within each clique. [PaintRows](Rainbow/PaintRows.lean)

In a rainbow subgraph the vertices landing in either clique induce a forest. Otherwise the earliest vertex on a cycle there would repeat its label. For any nonempty set of vertices landing in $A$, its earliest vertex has only one available label towards the rest of this set and at most two towards their union with $B$. Pulling back the partition proves the simultaneous assertion. The general linear lower bound, [Wu and Yan, Corollary 3.2](https://arxiv.org/pdf/2309.05606v1#page=5), is formalized here as [linear_lower](Rainbow/LinearLower.lean).

**Corollary 4.** Suppose a nonempty vertex set $S$ has minimum internal degree at least two. For each $x\in S$ suppose there are two adjacent neighbours of $x$ outside $S$. Different vertices of $S$ may use overlapping triangles. Then the graph fails `OrderedSplit` and has linear order.

*Proof.* The forest $R$ cannot contain all of $S$, since a finite nonempty minimum-degree-two graph has a cycle. Apply the deletion property to $T=S\cap L$. The chosen vertex already has two neighbours in $S\subseteq T\cup R$. Both outside neighbours must therefore lie in $L$, making a triangle there. [Obstacles](Rainbow/Obstacles.lean)

For $G_t$, take $S=\{0,1,2\}$. Use triangles $034,135,267$, respectively. The first two share vertex 3. In contrast, `Split` holds with $R=\{2,3\}$. The left side is a forest because in construction order each of its vertices has at most one earlier left neighbour. The same witness works for all subgraphs on this vertex set. This proves the linear assertion even for $G_0$. [Witness](Rainbow/Witness.lean)

## 4. Books with branches

Write $B_s$ for $K_2$ joined to an independent set of $s$ page vertices. Suppose a graph contains an induced $B_s$ on $D$. In each intermediate vertex set $D\subsetneq T\subseteq V$, suppose there is a vertex outside $D$ with at most one neighbour in $T$. This formulation allows trees attached at any vertex and separate forest components. See [Branches](Rainbow/Branches.lean).

**Theorem 5.** Fix integers $s\ge3$ and $m$. There is a positive integer $L$ such that for all sufficiently large $k$, simultaneously for all such graphs $F$ on at most $m$ vertices,

$$
 k^{4/3}/L < g(F,k)\le 12289 k^{4/3}.
$$

One realizable quota vector forces all these copies in every realization at the bad order.

*Proof.* The upper bound follows by restricting a rainbow copy to the book and applying the [earlier book upper bound](Rainbow/BookUpper.lean). For the lower bound we recall the finite ingredients with their precise units.

For a vertex set $U$ and a designated palette $J$, write $M(U,J)$ for the number of **ordered** pairs of distinct vertices in $U$ coloured in $J$. Each undirected edge contributes twice. Let every colour have at most $A$ edges and every colour in $J$ at most $b$ edges, with $b\ge1$ and $A\le b^2$. These parameters are independent of the row width in Section 2.

1. With $q=2(s-1)+1$ and $D_s=$ `Book.coeff q`, a set $U$ containing no rainbow $B_s$ satisfies $M(U,J)\le D_s b^2$ provided $|U|\le A$, $A|U|\le b^3$ and $|U|^3\le b^4$. This is the earlier [book_bound](Rainbow/BookLower.lean) with [spine_cover](Rainbow/Packing.lean). [force_on](Rainbow/DeepBook.lean) applies it to the subtype of $U$, verifying that restriction preserves ordered mass.
2. Fix $h=3+m+m^2$. From the full vertex set $U_0$, form $U_{i+1}$ by keeping vertices incident to more than $2h$ distinct colours inside $U_i$. The earlier [peel](Rainbow/Peel.lean) bounds the loss of ordered mass per round by $40h^2 b^2$. Thus [layer_mass](Rainbow/Embed.lean) bounds the loss in $h$ rounds by $40h^3 b^2$.
3. Apply the inherited [book_budget](Rainbow/FanBudget.lean) with parameter $D_s+40h^3$. For some fixed positive $L$ and all sufficiently large $k$ this supplies a valid distribution on $n=\lfloor k^{4/3}/L\rfloor$ vertices satisfying all the size restrictions above, with $\sum_{i\in J}w_i>(D_s+40h^3)b^2$. It has an unrestricted realization by [any_budget](Rainbow/AnyBudget.lean).

In every realization, $M(U_h,J)>D_s b^2$. The size restrictions persist under passage to subsets. We get a rainbow book in $U_h$. [deep_witness](Rainbow/DeepBook.lean)

Restore the deleted vertices of the target in reverse order. When moving from $U_{j+1}$ to $U_j$, all vertices already chosen are in $U_{j+1}$. At the image of the new vertex's parent, forbid the colours on ordered pairs of occupied vertices and the colours leading to occupied vertices. The two sets have sizes at most $m^2$ and $m$. For an isolated addition one may use any existing vertex in place of the parent. The parent sees more than $2h$ colours in $U_j$, so an unoccupied vertex is available and the added edge, if present, is fresh. At most $m$ steps are needed. [extend_core](Rainbow/Branches.lean)

The same deep book works for any permitted target selected after the realization. One failed order rules out every proposed threshold at most that order. The eventual upper bound yields existence of a least threshold. This gives the claimed strict lower bound by rounding down, without assuming monotonicity of realizability at successive individual orders. [BranchedBooks](Rainbow/BranchedBooks.lean)

## 5. The spanning pair and the single-edge jump

The common book has spine $02$ and pages $1,6,8,\ldots,7+t$. In $H_t$ the vertices $3,4,5,7$ are leaves with parents $0,0,1,2$. Thus Theorem 5 applies with $s=t+2$ and $m=8+t$ for $t\ge1$. All intermediate graphs contain $H_t$ and lie in $G_t$. Connectivity follows from the retained edges to earlier vertices. Upper degeneracy follows from the construction order in $G_t$ and lower degeneracy from the common triangle. To check maximality of the book, the eight-point base has at most two common neighbours on any edge, by kernel reduction. Each additional page contributes at most one to an old pair and itself has only two neighbours. The shared spine attains the upper bound. [FourCuts](Rainbow/FourCuts.lean) and [Stages](Rainbow/Stages.lean)

Let $A=g(H_t,k)$ and $B=g(G_t,k)$. Theorems 3 and 5 give $B\le2k-1$ and $LA>k^{4/3}$ eventually. Cubing gives $kB^3<(2L)^3 A^3$. The same inequalities give $MB<A$ eventually for every fixed real $M\ge0$. [Gap](Rainbow/Gap.lean)

Let $C=(2L)^3$ and denote the consecutive least thresholds by $a_0=A,a_1,a_2,a_3,a_4=B$. Each exists eventually by restriction to $H_t$. If $Ca_i^{12}\le k a_{i+1}^{12}$ at all four steps, substitution gives $C^4 A^{12}\le k^4 B^{12}$, contradicting the fourth power of the strict cubic gap. A successful step therefore exists for each sufficiently large $k$. If each of the four fixed steps succeeded only for bounded $k$, taking a common cutoff would contradict this. [OneEdge](Rainbow/OneEdge.lean)

This proves Theorem 1. The single-edge exponent describes a ratio on an unbounded set. The intermediate thresholds could still have known orders. We have no converse to Theorem 3 and no classification of all graphs of degeneracy two.

[Claim map](CLAIMS.md) · [Literature comparison](PRIORITY.md) · [Attribution and licences](NOTICE.md)
