# When a partition can miss a point

How large must an observable basis be before the [Boolean order of the
complemented regions](COMPLEMENTED_RECONSTRUCTION.md) can be ambiguous?
For **atomic region lattices** the least cardinal is the ultrafilter
number $\mathfrak u$. This holds even when both σ-frames have faithful
probabilities. In general the reaping number $\mathfrak r$ is a lower
bound and $\mathfrak u$ an upper bound.

Atomic means every nonzero region contains an atom, equivalently a
σ-frame point. This condition applies to the whole region order. A
faithful mixture of point laws does not by itself imply it. See the
[crowded example](CROWDED_COUNTEREXAMPLE.md).

## What counts as a basis?

Take a family $(b_i)_{i\in I}$ of opens. Require that an open $x$
belong to any σ-ideal containing all $b_i\le x$. Equivalently it is a
join of at most countably many such $b_i$, by forming the σ-ideal of
elements below such joins. The empty join is allowed. If all σ-ideals
are principal, ordinary join density suffices. This includes any
σ-frame with a faithful valuation.

For the bounds below the basis is only a hypothesis. The reconstruction
uses no basis as input. In particular one does not need a preferred
observable presentation or a countable selection of witnesses from
the entire basis.

## The two cardinals

A subset $S$ splits an infinite $R\subseteq\mathbb N$ if $R\cap S$
and $R\setminus S$ are both infinite.

* $\mathfrak r$ is the least size of a family of infinite sets with
  no common splitter. One gets the same minimum if every colouring
  must leave an **entire** row monochromatic. Adjoin all tails of
  each row. Conversely a monochromatic row cannot be split.
* $\mathfrak u$ is the least size of a base of a free ultrafilter on
  $\mathbb N$. Members of a base are in the filter and every member
  of the filter contains one of them.

We have $\aleph_0<\mathfrak r\le\mathfrak u\le\mathfrak c$. A countable
family of rows can be split by assigning two fresh integers opposite
colours for each row and repeating each row infinitely often. An
ultrafilter base always has an entire monochromatic row.

## From a gap to rows

Write $L=\mathcal S(X)$ and $C$ for its complemented elements.
A partition sum in $C$ is a pairwise disjoint sequence $(c_n)$ with
supremum $a$ such that **every subfamily** has a supremum in $C$.
The gap is $a\wedge\bigwedge_n c_n^c$. The supremum may be correct
even in $L$ while the gap is nonzero. The issue is whether the cells
continue to cover after restriction to any region.

Suppose that $A$ is nonzero inside the gap. Write $J$ for the
σ-ideal of opens vanishing on $A$, $H$ for the corresponding generalized
closed sublocale and $D$ for the least dense part of $H$. Then
$0<D\le A$. Set

$$
 W_i=O_{b_i}\wedge H \quad(b_i\notin J),\qquad
 R_i=\{n\mid c_n\wedge W_i\ne0\}.
$$

Here $O_u$ is the open region for $u$ and $F_u$ its closed complement.
There are two useful properties of these tests.

1. $D\le Y$ iff $Y$ meets every $W_i$. For necessity $D$ itself meets
   each test, by the clear congruence formula. For sufficiency we must
   show that every equality on $Y$ respects membership in $J$.
   If $x=y$ on $Y$ and $x\in J$, then $y$ vanishes on $H\wedge Y$.
   Every basic open below $y$ must belong to $J$, hence $y\in J$.
2. If countably many regions all miss $W_i$, some complemented
   neighbourhood of $W_i$ misses them all. After cutting each by
   $O_{b_i}$ it misses $H$, so it is below $O_{u_n}$ for some
   $u_n\in J$ by [generalized closed avoidance](ONE_POINT_RECONSTRUCTION.md).
   Use $O_{b_i}\wedge F_{\bigvee_n u_n}$. This works even if $J$
   is nonprincipal.

Every row is infinite. Otherwise choose by (2) a complemented
neighbourhood missing the tail. Subtract the finite initial cells.
The result still meets $D$ and misses every cell, contradicting the
least upper bound property of $a$.

Every $S\subseteq\mathbb N$ gives a complemented separator $v$ of
the two colours, by taking the subjoin on $S$. At least one of $v,v^c$
fails to contain $D$. By (1) some $W_i$ is on the other side, giving
an entire monochromatic row. Thus $|I|\ge\mathfrak r$.

## What a missed atom adds

If $A$ is an atom then $D=A$ and every test contains it. By (2)
each $W_i$ has a complemented neighbourhood $v_i$ missing all
$c_n$ with $n\notin R_i$. For two such neighbourhoods the intersection
still contains $D$, so the complement fails to contain $D$.
By (1) the intersection contains a test. Its row refines both rows.

Consequently the upward closure of the rows is a filter. It decides
every subset and contains no finite set, so it is a free ultrafilter.
This gives the stronger inequality $|I|\ge\mathfrak u$.

Below the respective bounds every partition sum has empty gap.
[Partition ideals and the map theorem](COMPLEMENTED_RECONSTRUCTION.md)
therefore reconstruct the lattice and its coframe maps. In particular
an isomorphism of the complemented orders extends uniquely when both
presentations satisfy the relevant bound. If the basis has size below
$\mathfrak u$, **every possible nonzero gap is pointless**. We have
not identified the least size for a pointless gap when the two
cardinals differ.

## Attainment

Take a free ultrafilter $U$ of character $\mathfrak u$ and its
[filter logic](FILTER_LOGICS.md) on $\mathbb N$. If $\mathcal F$ is
a base for $U$, the sets $F\cup\{n\}$ for $F\in\mathcal F$ and
$n\in\mathbb N$ form an observable basis. Conversely the nonempty
members of any observable basis form an ultrafilter base. Thus the
least basis size is exactly the character of $U$.

Compare with discrete $\mathbb N$. Both region lattices are atomic,
both admit faithful probability laws and both have complemented order
$\mathcal P(\mathbb N)$. The filter logic has an uncomplemented atom.
Every region of the discrete logic is complemented. Thus the bound
is sharp for **unmarked order isomorphism**, in addition to sharpness
for the particular trace construction.

## Lean references

* [ReapingNumber](../LocaleLean/Integration/ReapingNumber.lean) proves
  the inequalities and `attains_monochrome`.
* [PartitionRows](../LocaleLean/Integration/PartitionRows.lean) and
  [ClearHitTests](../LocaleLean/Integration/ClearHitTests.lean) give
  `rows_infinite`, `rows_decide`, `cut_separate` and `clear_tests`.
* [GapUltrafilter](../LocaleLean/Integration/GapUltrafilter.lean)
  gives `free_base`. [PartitionBounds](../LocaleLean/Integration/PartitionBounds.lean)
  gives `missed`, `missed_atom`, `recover` and `atomicRecover`.
* [UltrafilterWeight](../LocaleLean/Integration/UltrafilterWeight.lean)
  proves `weight`. [AtomicThreshold](../LocaleLean/Integration/AtomicThreshold.lean)
  proves `PartitionCardinal.atomic_ambiguity_iff` for each cardinal bound.

The cardinal characteristics and their elementary comparisons are
standard. The Lean statements use classical choice. No assumption
about the size of the continuum or priority claim is intended.
