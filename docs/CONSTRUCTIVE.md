# How much holds without choice?

This page follows one story through the library: sublocales and their inverse images, the
[zero-one law](ZERO_ONE.md#without-points), and random coins. It asks which parts can be proved
without `Classical.choice`, and what the other parts cost.

In Lean, excluded middle is derived from choice. So "without choice" here also means without
excluded middle. The axioms `propext` and `Quot.sound` are still used. `propext` makes two opens, or
two lower reals, equal when they have the same members. Removing it would mean replacing these
equalities by equivalences throughout, and has not been tried.

The check is automatic. After `lake build`, run
`lake env lean scripts/CheckConstructive.lean`. It inspects every declaration in
`LocaleLean/Constructive` except the comparison with the classical definitions, and the shared
results listed in the script.

## Summary

| Statement | Without choice? |
|---|---|
| Sublocales form a coframe, inverse image preserves meets and finite joins | yes |
| Images of an open cover the space iff stable sublocales missing it are empty | yes |
| The same with "nonempty" and "dense", as in `covers_iff` | equivalent to excluded middle |
| The neighbourhoods of the random part are the opens of full measure | yes, with lower reals |
| Zero-one law iff every open of less than full measure can be left | yes, if leaving may be adaptive |
| The same with one finite set of maps per precision | implies LPO, already for fair coins |
| Kolmogorov's zero-one law for arbitrary regions of coin sequences | yes |
| Random coins have no points | yes |

## The audit

These were the uses of choice in the original results.

| Result | Where choice entered | Outcome |
|---|---|---|
| `SigmaFrame`, `SigmaSublocale`, `pullback_sInf` | nowhere | nothing to do |
| `pullback_sup`, `pullback_closedSub` | Mathlib's `Order.Coframe.toDistribLattice` | removed |
| `densestSub` | the `grind` tactic | removed |
| `covers_iff` | proof by contradiction, and an enumeration taken from `Countable` | essential as stated, restated below |
| `σSup` on quotients, `DownSetSigma`, `FreeσFrame` | representatives for a sequence of classes | avoided, not removed |
| `generalizedClosed` | a witness for each term of a sequence | not needed here |
| `SigmaValuation`, `Random.ran`, `exits_iff` | `ENNReal`, proof by contradiction | new definitions |

Three traps are worth knowing.

* Mathlib's addition and order lemmas on `ℚ` use choice. Integers with `omega` and `ring` do not.
* `omega` on a goal of the form `P ↔ Q` uses choice. Prove the two directions separately.
* `Prop` becomes a σ-frame through its Boolean algebra, which uses excluded middle.
  `Constructive.Truth` gives the structure directly.

## Covering

Let a family of maps, closed under composition and enumerated, act on a σ-frame.

**Theorem** (`covers_iff_misses`). For each open $U$, the images of $U$ cover the space exactly when
every stable sublocale that misses $U$ is empty.

This speaks about one open and has no hypothesis that something is nonempty. The original
theorem quantifies over all $U\neq\bot$ and concludes that stable sublocales are dense. That form
cannot be proved constructively:

**Theorem** (`covers_iff_em`). `covers_iff` for all σ-frames is equivalent to excluded middle.

The one-point space is enough. Its opens are the propositions. Each nonempty sublocale of it is
dense, but "$U\neq\bot$ implies $U=\top$" is the law of double negation.

## Measures seen from below

The measure of an open is approximated by finitely many verified pieces, so it is known from
below. A `LowerReal` records which dyadic fractions $k/2^n$ are below the number. The statement
$x\le k/2^n$ is then the negation of $k/2^n<x$.

Subtraction is not available. Its place is taken by cancellation: if $x+z\le y+z$ and $z$ is
bounded, then $x\le y$ (`LowerReal.le_of_add_le_add`). With it the relation

$$
\mu(U\vee V)\le\mu(U\wedge V)
$$

is a σ-congruence on opens. This is the random part, `LowerValuation.ran`. An open contains it
exactly when it has full measure (`ran_le_openSub_iff`). The space need not be fitted for this.

*Null* means having neighbourhoods of measure at most $2^{-n}$ for each $n$. *Deficient* means
having a neighbourhood $U$ and a fraction $q$ with $\mu(U)\le q<\mu(X)$. For finite classical
valuations these agree with outer measure zero and less than full outer measure, and the random
parts agree on fitted spaces ([Compare.lean](../LocaleLean/Constructive/Compare.lean)).

## Leaving by a strategy

Classically, the zero-one law holds when each open $U$ of less than full measure is eventually left:
the part staying in $U$ under finitely many maps can be made as small as desired. The infimum over
finite sets of maps is the measure of the part that stays forever. Constructively it need not be.

The right condition uses a *strategy* (`Leaves`). A strategy is a well-founded plan. At each step it

* stops, if the current open is inside a chosen small open $W$, or
* applies one more map, or
* splits the current open into countably many parts and continues separately on each.

**Theorem** (`core_le_openSub_iff`). The part that stays in $U$ forever is inside $W$ exactly when
there is a strategy for leaving $U$ that ends in $W$.

**Theorem** (`zero_one_iff`). Every stable deficient sublocale is null exactly when every open of
less than full measure can be left by strategies ending in arbitrarily small opens.

One finite set of maps is a strategy without splitting. For the converse:

* If all opens have *located* measure, also known from above, then finite sets suffice
  (`Exits.finiteExits`). Excluded middle makes every measure located.
* For the fair coin and flips of coins, finite sets for all opens of less than full measure
  imply LPO (`lpo_of_finiteExits`). LPO says that each binary sequence has a $1$ or is
  constantly $0$.

For the second point, take a binary sequence $\alpha$ and let $U$ say "coin $n$ is heads, where
$n$ is the place of the first $1$ of $\alpha$". Its measure is at most $1/2$. Once inside $U$ we
know $n$ and can flip coin $n$. A finite set of flips fixed in advance bounds $n$, and then
finitely many values of $\alpha$ decide the question. Whether LPO is also sufficient has not been
examined.

## Random coins

An open of the space of coin sequences is a set of finite words closed under extension that contains
$w$ whenever it contains $w0$ and $w1$. Joins are generated inductively, so no representatives are
chosen. The fair law counts verified words of each length.

**Theorem** (`tail_zero_one`). Let $Z$ be any sublocale of this space that is stable under flipping
finitely many coins. If $Z$ is deficient, then $Z$ is null.

The proof gives explicit neighbourhoods. Suppose $Z$ is inside $U$ and inside $A$. Consider a word
$w$ in $U$ of length $n$. Inside $w$, replace $A$ by the sequences whose flips in the first $n$
coins are all in $A$. Joining over all $w$ gives a new neighbourhood of $Z$, and

$$
\mu(\text{new})\le\mu(U)\,\mu(A)
$$

in the sense that upper bounds multiply (`AtMost.improve`). Repeating this from $\mu(U)\le q<1$
gives neighbourhoods of measure at most $q^k$. The number of flips depends on $w$, so this is a
strategy.

**Theorem** (`random_pointless`). The random part of the fair law has no points.

The words that miss a given point have full measure together. The proof does not produce the
coin sequence of the point, which would need a choice at each coin.

## What is missing

* The classical law has two cases, null or containing the random part. Here the hypothesis is that
  $Z$ is deficient. A sublocale that is not deficient has only neighbourhoods that are *not*
  bounded away from full measure, which is weaker than being full.
* The space of coins is not shown to be fitted. The usual proof covers an open by its words, and
  whether a word belongs to an open is not decidable.
* `fair` is not compared in Lean with the existing law on Cantor space.
* Only flips are treated. Permutations and shifts of coins are open.
* The law `exits_iff` for infinite measures has not been carried over.

No literature search has been made for this page, so nothing here is claimed to be new.

## Lean files

| File | Contents |
|---|---|
| [Truth.lean](../LocaleLean/Constructive/Truth.lean) | The opens of a point |
| [Covers.lean](../LocaleLean/Constructive/Covers.lean) | The covering law and its classical form |
| [LowerReal.lean](../LocaleLean/Constructive/LowerReal.lean) | Dyadic lower reals, addition, cancellation |
| [LowerValuation.lean](../LocaleLean/Constructive/LowerValuation.lean) | Valuations, the random part, null sublocales |
| [ExitStrategy.lean](../LocaleLean/Constructive/ExitStrategy.lean) | Strategies and the zero-one law |
| [Located.lean](../LocaleLean/Constructive/Located.lean) | When finite sets of maps suffice |
| [CoinFrame.lean](../LocaleLean/Constructive/CoinFrame.lean) | Coin sequences and the fair law |
| [CoinPoints.lean](../LocaleLean/Constructive/CoinPoints.lean) | Absence of points |
| [Kolmogorov.lean](../LocaleLean/Constructive/Kolmogorov.lean) | Kolmogorov's zero-one law |
| [UniformExit.lean](../LocaleLean/Constructive/UniformExit.lean) | Finite sets of flips imply LPO |
| [Compare.lean](../LocaleLean/Constructive/Compare.lean) | Agreement with the classical notions |
