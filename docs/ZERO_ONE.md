# Which parts of a space can be invariant?

A Vitali set is a set of reals built to respect a countable dense group of
translations. As a set it can avoid its own translates. As a sublocale it
cannot, and [every piece of a Vitali partition](EUCLIDEAN_MEASURE.md)
contains the same random part. This page explains why. The random part is
contained in **every** invariant sublocale that is not null.

All the results have Lean proofs. No claim of priority is intended.

## Three kinds of invariant sublocale

Let $Q$ be a countable dense group of translations of $E=\mathbb R^n$,
$n\ge1$, and let $Z$ be any sublocale fixed by $Q$. Exactly one of the
following holds.

1. $Z$ is empty.
2. $Z$ is null and contains the smallest dense sublocale $D$.
3. $Z$ contains the random part $R$, so
   $\lambda^*(Z\wedge U)=\lambda(U)$ for every open $U$.

Here $R$ identifies opens that agree almost everywhere. Both bounds are
attained, and $D<R$ (`densestSub_lt_aeSub`).

* $D$ is the least nonempty invariant sublocale (`isLeast_dense`).
* $R$ is the least invariant sublocale that is not null (`isLeast_random`).

So the translations, together with the knowledge of which sublocales are
null, determine the random part. The numerical values of the measure are
not needed. Neither $D$ nor $R$ depends on the choice of $Q$, and both are
fixed by every isometry.

The second kind has a least member but no maximal one (`not_maximal_null`).
Adding one more orbit of $Q$ keeps a sublocale null and invariant, and a
sublocale that contains every orbit is the whole space.

One consequence is that two nonempty invariant sublocales always overlap. Two
that are not null overlap in full measure, and so does any family of them,
of any size. Sets behave differently. The cosets of $Q$ are pairwise
disjoint invariant sets.

## No Vitali sublocale

**Theorem** (`null_of_null_overlaps`). If the translates of a sublocale $Z$
by a dense group have null pairwise overlaps, then $Z$ is null.

Infinitely many translates of a bounded part of $Z$ fit in one ball, and the
measure adds up over null overlaps. This is the usual argument that a
Vitali set is not measurable. For sublocales it has no exceptions. A
countable group cannot then cover the space with the translates of $Z$,
since a countable join of null sublocales is null.

In the other direction, the translates of any sublocale that is not null
do cover the random part (`random_le_translates`).

## Ergodicity in general

Let $X$ be a second countable space whose opens are fitted, for example any
second countable regular space, with a locally finite Borel measure $\mu$.
The measure may be infinite. Write $R_\mu$ for its random part.

**Theorem** (`ergodicSMul_iff`). Let a countable group act by
homeomorphisms that preserve $\mu$, with $\mu$ outer regular. The action is
ergodic exactly when every invariant sublocale is null or contains $R_\mu$.

Ergodicity is a statement about invariant *measurable* sets. The theorem
extends it to all invariant sublocales, including those with no points and
those spanned by nonmeasurable sets. For one map there is a similar
statement.

**Theorem** (`ergodic_iff`). Let $\mu$ be finite and outer regular, and let
$f$ be continuous and measure-preserving. Then $f$ is ergodic exactly when
every sublocale that $f$ maps into itself is null or contains $R_\mu$.

For example, multiplication by $n\ge2$ on the circle is ergodic, and it has
many invariant closed sets. All of its invariant sublocales obey the zero-one
law (`UnitAddCircle.times_zero_one`).

The topological version needs no measure and no fittedness.

**Theorem** (`isMinimal_iff`). A countable group of homeomorphisms has only
dense orbits exactly when every nonempty invariant sublocale is dense.

| | Hypothesis on the action | Least invariant sublocale |
|---|---|---|
| Topology | every orbit is dense | the smallest dense one, among the nonempty |
| Measure | ergodic | the random part, among those not null |

## The proof

Suppose $Z$ is invariant and does not contain $R_\mu$. By fittedness some open
$U\ge Z$ has a complement of positive measure. Every translate of $U$
also contains $Z$. The intersection $G$ of the translates, taken as a set of
points, is a $G_\delta$ and is invariant. It is not conull, so by ergodicity
it is null.

It remains to pass from the set $G$ back to the sublocale $Z$. That is the
**null $G_\delta$ criterion** (`outerSub_eq_zero_of_iInter`): if $Z$ lies below
countably many opens whose intersection as a set is null, then $Z$ is null.
Inside an open set of finite measure, finite intersections of the $U_i$ are
open neighbourhoods of $Z$ and their measures tend to zero. An increasing
sequence of such open sets covers the space.

So the invariant sublocale need not be measurable in any sense. It is
enough that its open neighbourhoods are.

For translations of $E$, ergodicity is `ergodic_of_dense`. Mathlib's theorem
that dense actions are ergodic assumes a finite measure, so this uses the
[Steinhaus argument](EUCLIDEAN_MEASURE.md#infinitely-many-disjoint-sets-each-of-full-measure)
instead.

## Questions

* Two ergodic measures for the same group give two random parts. Each
  part is null for the other measure or contains the other part. What is
  the meet of the two when they are mutually singular? For coins of
  different bias it is [already nonempty](COIN_FREQUENCIES.md).
* Does the zero-one law hold for a σ-frame without points, with the measure
  algebra in place of the $G_\delta$ set $G$?

## Lean files

| File | Contents |
|---|---|
| [Invariant.lean](../LocaleLean/SigmaSublocale/Invariant.lean) | Action of homeomorphisms on sublocales, minimal actions |
| [ZeroOne.lean](../LocaleLean/Measure/ZeroOne.lean) | The null $G_\delta$ criterion and both ergodic theorems |
| [EuclideanZeroOne.lean](../LocaleLean/Measure/EuclideanZeroOne.lean) | Translations of Euclidean space |
| [CircleZeroOne.lean](../LocaleLean/Measure/CircleZeroOne.lean) | Multiplication on the circle |
