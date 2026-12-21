# Measuring every part of Euclidean space

Assuming choice, no countably additive measure on all subsets of
$\mathbb R^n$ ($n\ge1$) is invariant under isometries and gives the unit
cube measure one.
Example 4.7 of [Simpson's paper](mrs.pdf) shows what changes when the
parts of space are sublocales. All the results below have Lean proofs,
in [Euclidean.lean](../LocaleLean/Measure/Euclidean.lean) unless another
file is named. They hold for any finite-dimensional real inner product
space $E$.

## The measure

Let $\lambda$ be Lebesgue measure on the opens of $E$. A second countable
regular space is fitted, so Simpson's Theorem 1 extends $\lambda$ to a
σ-continuous valuation $\lambda^*$ on all σ-sublocales (`volumeSub`).

* **Invariance.** $\lambda^*(e^{-1}Z)=\lambda^*(Z)$ for every isometry $e$
  and every sublocale $Z$ (`volumeSub_isometry`).
* **Every subset has a value.** A set $S$ spans the least sublocale
  containing its points, `ofSet S`. Its measure is the Lebesgue *outer*
  measure of $S$, which is the usual value when $S$ is measurable
  (`volumeSub_ofSet`).

Simpson's proof of invariance uses fittedness. It can be avoided. If a
map $f$ of σ-frames preserves the measure of opens, then every open cover
of $Z$ pulls back to a cover of $f^{-1}Z$ with the same price, so
$\nu^*(f^{-1}Z)\le\mu^*(Z)$. An inverse map gives the other inequality.
This is `outerSub_pullback_eq` in
[Invariance.lean](../LocaleLean/Measure/Invariance.lean).

## Subsets among the sublocales

Two opens agree on `ofSet S` when they contain the same points of $S$.
In [OfSet.lean](../LocaleLean/SigmaSublocale/OfSet.lean), on any T₁ space:

* `ofSetEmbedding` embeds the powerset in the lattice of sublocales, and
  `ofSet_iUnion` takes arbitrary unions to joins.
* Intersections are not preserved. `ofSet_inf_ne_bot_of_dense` shows that
  two dense sets always overlap as sublocales, even if they are disjoint.
  `singleton_le_inf` says the points of the overlap are the common points,
  so here there are none.

For $n\ge1$ the rational points of $\mathbb R^n$ and their complement
overlap in a nonempty sublocale with no points and measure zero
(`rational_overlap`).

## Where the paradoxes go

Modularity turns the failure of additivity into a measurement
(`volume_add_volume`):

$$\lambda(S)+\lambda(T)=\lambda(S\cup T)+\lambda^*(S\wedge T),$$

where $\lambda$ on sets is outer measure and $S\wedge T$ is the
intersection *as sublocales*. If $S$ and $T$ are disjoint, their overlap
has no points and carries exactly the excess mass.

**Theorem** (`exists_positive_overlap`). Take countably many sets $A_i$ and
isometries $g_i$. If $\lambda(\bigcup_i A_i)<\lambda(\bigcup_i g_iA_i)$,
then some $A_i$ and $A_j$ with $i\ne j$ overlap, as sublocales, in
positive measure.

If all the overlaps were null, the sublocale measure would be additive on
the pieces. Moving them preserves each measure, so they could not cover
more than they started with. The theorem therefore applies to any
Banach–Tarski decomposition. The Lean development does not construct one,
but it does construct Vitali's.

## A Vitali set

Take a countable dense subgroup $Q$ of $E$, where $E$ has dimension at
least one, and use choice to pick one point of the unit ball from each
coset of $Q$. Call the resulting set $V$. Its translates by elements of
$Q$ are disjoint and cover $E$.

Infinitely many elements $s_0,s_1,\dots$ of $Q$ lie in the unit ball. The
translates $s_i+V$ all fit in a ball of radius 2, yet moving them one by
one to the other cosets covers $E$. The theorem above gives two of them
that overlap in positive measure. Translating back by $s_i$ puts one of
the two at $V$ itself.

**Theorem** (`exists_vitali`, in
[Vitali.lean](../LocaleLean/Measure/Vitali.lean)). There are a set $V$ in
the unit ball and a vector $r$ such that

* $V$ and $r+V$ are disjoint sets,
* $\lambda^*(V\wedge(r+V))>0$, although $V\wedge(r+V)$ has no points,
* $\lambda(V\cup(r+V))<\lambda(V)+\lambda(r+V)$ for outer measure,
* $V$ is not Lebesgue measurable.

The last item follows from the second: a measurable set of finite measure
has null overlap with every disjoint set of finite outer measure
(`overlap_null`). So the overlap is a direct witness that $V$ is not
measurable.
