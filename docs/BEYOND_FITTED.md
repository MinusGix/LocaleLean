# Measures and reconstruction beyond fitted σ-frames

Alex Simpson's [*Measure, Randomness and Sublocales*](mrs.pdf),
Theorem 1, proves the outer-measure theorem on fitted σ-locales.
Example 4.4 shows why the ordinary definition fails on the Sierpiński
locale. Section 7, p. 28, suggests using Boolean combinations of
open and closed sublocales to extend the theorem to arbitrary σ-locales.

The following distinction matters. **Even a faithful probability on a
countably based σ-frame can have no σ-valuation extension at all.**
There is, however, an exact criterion for Simpson's ordinary construction,
and a weaker sufficient hypothesis for null reconstruction.
The [Boolean extension theorem](BOOLEAN_EXTENSION.md) gives an
exact criterion for the proposed Boolean construction in terms of
[finite prices on the original logic](BOOLEAN_EXTENSION.md#a-test-on-the-original-logic-alone).
For a faithful finite law it decides existence of any extension.

Throughout, $X$ is a σ-frame, $\mu$ a σ-valuation on it, $L=\mathcal S(X)$,
$O_x$ the open sublocale and $F_x$ its closed complement. Write
$\mu^*(A)=\inf_{A\le O_u}\mu(u)$. All results here have Lean proofs
using classical choice. The negative result concerns the proposal in
Section 7 and leaves Simpson's theorems intact.

## The exact overlap criterion

For every finite-price $w$, every $x$ and every $\epsilon>0$, require
an open $v$ with

$$
         w\le x\vee v,\qquad \mu(x\wedge v)<\epsilon .\tag{A}
$$

For a finite law it suffices to take $w=1$. The following are equivalent.

1. (A) holds.
2. The ordinary outer price is additive on disjoint pairs.
3. The ordinary outer price is a σ-valuation.
4. All three conclusions of Simpson's Theorem 1 hold. In addition to
   being a σ-valuation, the outer price is cocontinuous on nonempty
   filtered families with a finite-price member and is stably
   σ-continuous when $\mu$ is σ-finite.

Fittedness implies (A) for every law. A [paired example](LAYERS.md)
satisfies (A) for a faithful probability despite failing fittedness.
The criterion and its implications are in
[ApproximateComplements.lean](../LocaleLean/Measure/ApproximateComplements.lean).

### Necessity

It even suffices to have the split identity

$$\mu(w\wedge x)+\mu^*(O_w\wedge F_x)=\mu(w)$$

on every finite $w$. Choose a neighborhood $O_u$ of the difference
with price within $\epsilon$ of its infimum. Then $w\le u\vee x$.
Put $v=w\wedge u$. The opens $w\wedge x$ and $v$ join to $w$.
By modularity their overlap costs less than $\epsilon$.

### Sufficiency

For an open filter $\mathcal F$ of finite infimum cost, Simpson's
measure congruence $r(\mathcal F)$ identifies $a,b$ if their two
one-sided differences on some finite-cost $t\in\mathcal F$ can be
made arbitrarily cheap. It has outer price $\mu^\circ(\mathcal F)$,
the infimum of the filter's prices. Those facts do not require fittedness.

Here is the replacement for the fittedness step. If $Z$ has finite
outer price and every neighborhood of $Z$ belongs to $\mathcal F$,
then under (A)

$$r(\mathcal F)\le Z.$$

Indeed let $a\equiv_Z b$. Then $Z\le O_{a\wedge b}\vee F_{a\vee b}$.
Choose $O_w\ge Z$ with finite price. Apply (A) to $w,a\vee b$ and
take $t=w\wedge((a\wedge b)\vee v)$. This is a neighborhood of $Z$.
Both one-sided differences on $t$ cost at most $\mu((a\vee b)\wedge v)$,
which is less than $\epsilon$. This is `ApproximateComplements.below`.

Use the generated filter of the neighborhoods of $Y$ and $Z$, both
of finite price. Its measure congruence lies below $Y\wedge Z$. The
outer price of the meet is therefore exactly the filter price.
Modularity follows from modularity on filters. Infinite summands are
immediate by monotonicity. The ascending-sequence identity for the
ordinary outer price already holds on every σ-frame.

For a filtered family having one finite member, use the filter generated
by the union of all neighborhood filters. Each family member contains
a finite-price family member, so the same congruence lies below the
whole meet. Cocontinuity on filters finishes. For σ-finite $\mu$, cut
by an increasing exhaustion of finite-price opens to obtain stable
σ-continuity. Only the established join laws for open cuts are used.

## The weaker condition for null reconstruction

It suffices that for nested tests of the same finite cost the difference
has outer price zero.

$$a\le b,\quad \mu(a)=\mu(b)<\infty
  \quad\Longrightarrow\quad \mu^*(O_b\wedge F_a)=0.\tag{N}$$

Both (A) and faithfulness imply (N). Faithfulness alone does not imply
(A), as the lower-ray example below shows. Under (N), the
[exact countable-meet criterion](NULL_CRITERION.md) continues to hold.

* The canonical trace reconstructs the interval below the join $D$
  of the nulls iff (L) holds, equivalently iff the bounded-join
  completion is isomorphic to **some** σ-sublocale lattice.
* The trace reconstructs the whole lattice iff (L) holds and every
  nonempty region contains a nonempty null part.
* For σ-finite laws, (L) is equivalent to boundedness of every
  bounded-join ideal missing the null core except at bottom.

For **all** σ-frames and laws, the last detection condition is equivalent
to injectivity of the trace. Indeed principal congruences are complemented
and meet-generate. Given a failed comparison, cut the larger candidate
by the complement of a separating principal constraint and detect a
nonzero null piece there.

### Why (N) works

Define the null core $R$ as the meet of all $v$ having a null complement.
For **any** law a complemented $k$ is null iff $R\le k^c$. For the
nontrivial direction, $k^c$ is Lindelöf in the dual congruence frame.
Select a countable submeet below $k^c$. The join of the corresponding
null complements is null and joins with that submeet to top, by the
coframe law. It therefore contains $k$.

It follows that $a\equiv_R b$ precisely when both one-sided differences
are null. Such an identification preserves the price. Indeed
$\mu(b)-\mu(a)\le\mu^*(O_b\wedge F_a)$, by covering the difference
with an open and using subadditivity. Thus $\mu$ descends to the
quotient at $R$, and (N) is exactly faithfulness there on comparable
finite-price opens. See [NullDifferences.lean](../LocaleLean/Integration/NullDifferences.lean),
`null_complemented_iff`, `nullCore_rel` and `nullDifferences_iff`.

Given (L), choose a countable sequence of finite-price opens $u_i$ with
$D\le O_{\bigvee_i u_i}$. This requires no fittedness. On the interval
determined by

$$R'=R\wedge O_{\bigvee_i u_i}$$

there is a faithful finite law. Reweight the restrictions to $u_i$ with
the [positive summable coefficients](NULL_CRITERION.md#first-localize-the-law).
Equality of prices for nested opens forces equality in each summand
because all coefficients are positive. Apply (N) on each $u_i$ to
obtain equality on $R'$. Conversely the relative countable join law
for open restrictions shows the weighted law descends to $R'$.

The relative interval below $R'$ therefore admits the countable
selection argument. Every region below $D$ disjoint from all complemented
nulls lies below $R'$. These are exactly the two inputs to the general
coframe proof. See [SelectionWithoutFit.lean](../LocaleLean/Integration/SelectionWithoutFit.lean),
`selecting_law`, `interval_iff`, `representation_iff` and `trace_iff`.
This proof does not assert (N) is necessary. A countable basis already
suffices for interval reconstruction independently of the law.

## Boolean neighborhoods determine any successful extension

A constructible region is a finite Boolean combination of open regions.
For any $Z$, the constructible supersets of $Z$ form a filtered family
with meet $Z$. Each principal constraint has the form
$F_{a\vee b}\vee O_{a\wedge b}$, and these constraints suffice for
the meet.

A finite σ-valuation on $L$ is determined on constructible regions
by its restriction to opens. Cutting by $O_u$ gives restriction to
$u$. Cutting by $F_u$ gives the difference between the original
price and that restriction. Iterating these splits computes all
finite Boolean combinations. Consequently a **cocontinuous** finite
extension, if one exists, is unique and satisfies

$$\nu(Z)=\inf\{\nu(C):Z\le C,\ C\text{ constructible}\}.$$

It agrees with the ordinary outer extension precisely under (A).
See [BooleanTests.lean](../LocaleLean/Measure/BooleanTests.lean),
`agree_constructible`, `boolean_price`, `open_ext` and `ordinary_iff`.

The [extension theorem](BOOLEAN_EXTENSION.md) constructs a Boolean
price even when no extension exists. It is the mass of the greatest
sublaw carried by the region, is always modular, and bounds every
extension from above. Its failure of σ-continuity can be measured
exactly. For a nonfaithful law there can even be
[extensions but no cocontinuous one](EXTENSION_EXAMPLES.md#an-extension-with-no-canonical-extension).

## Why a general extension theorem fails

Take $X=[0,1]$ as a σ-frame with its usual order. The element $u$
names the ray $[0,u)$ of $[0,1)$. The law $\mu(u)=u$ is a faithful
probability and the logic has a countable basis.

**Every finite σ-valuation on $\mathcal S(X)$ vanishes identically.**
In fact this holds for every nontrivial countably based densely ordered
chain of opens. Here are the three ingredients.

1. Countably many points join to top in the sublocale lattice. Use
   thresholds $t$ from a countable basis below top. The point
   $p_t(u)=[t<u]$ preserves countable joins and finite meets. These
   points separate all pairs of opens, so the intersection of their
   congruences is equality. Each point is an atom.
2. In any densely ordered σ-frame, no sublocale atom is complemented.
   If an atom had complement $Q$, choose a pair of different opens
   identified by $Q$. Replace them by their meet and join $a<b$.
   Choose $a<c<b$. Then $O_c\wedge F_a$ and $O_b\wedge F_c$ are
   disjoint nonempty regions below the atom.
3. In any coframe covered by a sequence of atoms, a finite σ-valuation
   can charge only complemented atoms. Indeed stable σ-continuity
   implies that a positive atom must meet some member of any countable
   cover. Use the increasing finite partial joins and finite
   distributivity. Delete all occurrences of that atom from the
   cover by atoms. The join of the remaining atoms must be proper.
   It joins with the deleted atom to top, and misses it by minimality.
   Hence it is a complement.

In this example each covering atom costs zero. By σ-continuity the
whole costs zero. Alternatively, for the specific length law a point
at $t$ lies in the Boolean region $O_u\wedge F_t$ for every $u>t$.
The forced prices $u-t$ tend to zero. Countably many rational
thresholds already cover top.

The proof rules out **any** σ-valuation extension of length, without
assuming cocontinuity or prescribing an extension formula. What fails
for an attempt using Boolean neighborhoods is already visible at a
countable join. See [AtomicLaws.lean](../LocaleLean/Integration/AtomicLaws.lean)
and [LowerRays.lean](../LocaleLean/Integration/LowerRays.lean),
`stable_zero_of_dense_chain` and `LowerRays.no_extension`.

A different [rational-ray example](EXTENSION_EXAMPLES.md#moving-one-price-on-a-chain)
exhibits a countably based logic with both extendible and nonextendible
faithful probabilities. They can agree on all opens except one and
give identical ordinary outer null regions.
