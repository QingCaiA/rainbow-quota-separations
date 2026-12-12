# Four edges separate rainbow quota thresholds

[中文说明](README.zh-CN.md) · [Research note](PAPER.md) · [Lean theorem index](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification log](verification/check.txt)

Two connected graphs on the **same vertices**, both of degeneracy two, can satisfy the same two-forest test and have the same largest book on the same spine, yet have asymptotically separated thresholds.

![Example with nine vertices. The same induced book on spine 02 is highlighted in green. Adding the four dashed edges changes the threshold from four-thirds power to linear.](pair.svg)

For every fixed integer $t\ge1$, start with triangle $012$ and place $3,4,5,6,7$ on edges $01,03,13,02,26$ respectively, joining each new vertex to both endpoints. Add $t$ further pages on $02$. Call this 2-tree $G_t$. Delete $13,34,35,67$ to form $H_t$. Then

$$
g(G_t,k)=\Theta_t(k),\qquad g(H_t,k)=\Theta_t(k^{4/3}).
$$

The parameter $g(F,k)$ is the least starting order from which **every** complete graph and **every** ordered vector of $k$ nonnegative colour counts summing to the number of edges allow a realization avoiding a globally rainbow copy of $F$. Copies are ordinary subgraphs. See [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

## What separates the graphs

* **A stricter sufficient test for linear order.** The earlier `Split` condition asks for two induced forests $L,R$ and at most two cross neighbours at each vertex of $L$. We additionally require that each nonempty $T\subseteq L$ have a vertex with at most one neighbour in $T$ and at most two in $T\cup R$. At $n\ge\max(2,2k-1)$ every quota vector admits [one colouring](Rainbow/Ordered.lean) for which all rainbow subgraphs meet this stronger condition. The construction uses [unequal row lengths](Rainbow/Unequal.lean).
* **A counterexample to the converse of the old test.** Each $G_t$, even $G_0$, satisfies `Split` but fails the stronger deletion condition. It has linear order by [a general obstruction](Rainbow/Obstacles.lean). The new test has no claimed converse.
* **Books with trees attached.** [An extension theorem](Rainbow/BranchedBooks.lean) retains the four-thirds order of every fixed book with at least three pages under arbitrary fixed tree attachments. It applies to $H_t$.
* **A single-edge consequence.** Each of the [five stages](Rainbow/Stages.lean) restoring the four edges has the same maximum book size $t+2$. For [some fixed step](Rainbow/OneEdge.lean) from $P$ to $Q$, a constant $C>0$ satisfies $k\,g(Q,k)^{12}< C\,g(P,k)^{12}$ for arbitrarily large $k$. When the step can depend on $k$, this holds for all sufficiently large $k$.

[The endpoint comparison](Rainbow/Gap.lean) holds eventually for every constant multiplier. The single-edge conclusion gives a polynomial ratio along an unbounded set. Neither result identifies a fourth growth order. The full degeneracy-two problem remains open here.

## Reproduce

Use Git, Python 3.10+ and Lean 4.19.0 (commit `6caaee842e94`) via elan. The [manifest](lake-manifest.json) fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins eight other packages.

~~~sh
git clone https://github.com/QingCaiA/rainbow-quota-separations.git
cd rainbow-quota-separations
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
~~~

When the matching dependencies are already built, use `python verify.py --packages PATH_TO_PACKAGES --record`. The verifier checks checkout revisions and tracked changes. It rebuilds the project sequentially with `lean -j1 -DwarningAsError=true` in a fresh directory, rejects unexpected proof constructs, checks that every named public lemma and theorem has an axiom query, and compares the input hashes before and after verification.

[Audit.lean](Audit.lean) prints the definitions and theorem types, then collects transitive axioms for every project declaration. [Replay.lean](Replay.lean) resubmits the declarations to a separate kernel environment containing only external imports. No package source or binary cache is shipped. The external Lean release and package build products are trusted inputs to this check. Individual checks in a standard Lake checkout can also be run with

~~~sh
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean
~~~

The [recorded verification](verification/check.txt) covers 65 project modules and 313 named public results, with 1,319 distinct declarations including 1,100 theorem declarations. One repeated equation lemma is identical. The transitive axiom union contains only `propext`, `Classical.choice` and `Quot.sound`. The record ends with SHA-256 hashes for the verification inputs.

## Scope and credit

The prior book and degeneracy-two libraries supply the background results, including the general linear lower bound and the original book orders. The new contributions and exact dependencies are distinguished in [CLAIMS.md](CLAIMS.md) and [NOTICE.md](NOTICE.md). QingCaiA, 13 December 2026, with OpenAI Codex assistance. No peer review or priority claim. Code is MIT. The note, illustration and documentation are CC BY 4.0.
