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
| The same with "nonempty" and "dense", as in `covers_iff` | equivalent to excluded middle; holds up to a double negation |
| The neighbourhoods of the random part are the opens of full measure | yes, with lower reals |
| Zero-one law iff every open of less than full measure can be left | yes, if leaving may be adaptive |
| The same with one finite set of maps per precision | equivalent to "partial numbers are bounded"; cannot fail |
| A stable region is null or contains the random part | equivalent to excluded middle; weaker second half holds |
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

Four traps are worth knowing.

* Mathlib's addition and order lemmas on `ℚ` use choice. Integers with `omega` and `ring` do not.
* `omega` on a goal of the form `P ↔ Q` uses choice. Prove the two directions separately.
* `omega` on a goal that is an arbitrary proposition also uses choice, because it argues by
  contradiction. State the arithmetic contradiction separately.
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

**Theorem** (`covers_iff_not_not`). With "nonempty" and "dense" as in the original, the statement
holds if the two conclusions are weakened to "it is absurd that the images do not cover" and
"it is absurd that $U\neq\bot$".

So the only loss is the step from "not empty" to a witness. For coins a witness is a word:

**Theorem** (`flips_cover_iff`). The images of an open of the coin space under flips of finitely
many coins cover the space exactly when the open contains a word.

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
* Without any assumption it is absurd that no finite set suffices (`Exits.not_not_finite`).
* Finite sets always suffice exactly when *partial numbers are bounded*. This is the next section.

## What one finite set costs

A *partial number* is a set of natural numbers with at most one member. It is a number that may
not be there. *Partial numbers are bounded* if each such set has an upper bound
(`PartialBounded`). Excluded middle implies this, and it implies LPO, which says that each binary
sequence has a $1$ or is constantly $0$.

**Theorem** (`finiteExits_iff`, `finiteExits_all_iff`). The following are equivalent.

1. Partial numbers are bounded.
2. For the fair coin, one finite set of flips per precision suffices to leave each open of less
   than full measure.
3. For every space, every finite valuation and every family of maps, an open that can be left by
   strategies can be left by finite sets of maps.

*From 2 to 1.* Let $P$ be a partial number and let $U$ say "coin $n$ is heads, where $n$ is the
member of $P$". Its measure is at most $1/2$. Once inside $U$ we know $n$ and can flip coin $n$.
A finite set of flips fixed in advance bounds $n$.

*From 1 to 3.* A strategy may split an open into infinitely many parts, and each split has to be
cut off somewhere. For each of finitely many fractions, the stage at which the measure passes it
for the first time is a partial number. A common bound is a good place to cut.

So the difference between the two forms of the zero-one law is a single question: when must the
bound be named? A strategy names it after it has looked at the point. A finite set names it before.

A bound for one partial number cannot fail to exist, which gives the double negation above.

## Opens given by a list

Call an open of the coin space *listed* if its words can be found by a search (`Listed`). Opens
that come from explicit data are listed. The prices drop.

| Statement about the coin space | all opens | listed opens |
|---|---|---|
| A nonempty open covers the space under flips | excluded middle | Markov's principle |
| An open that is not of less than full measure is full | excluded middle | Markov's principle |
| Finite sets of flips suffice | partial numbers are bounded | LPO |

Each entry is an equivalence ([Prices.lean](../LocaleLean/Constructive/Prices.lean),
`listed_finiteExits_iff`). Markov's principle says that a search that cannot fail succeeds.
Excluded middle implies boundedness of partial numbers, which implies LPO, which implies Markov's
principle. That these implications cannot be reversed is not proved here.

For the last row, one number is enough: if the measure of $U$ itself is known from above, then
finite sets of flips leave $U$ (`finiteExits_of_located`). Such a measure gives an $m$ for which the
first $m$ coins nearly decide $U$, and all flips of these $m$ coins can be used everywhere.

## The second half of the zero-one law

Classically a stable sublocale is null or contains the random part. For coins this dichotomy is
equivalent to excluded middle (`dichotomy_em`): the open "the whole space if $p$" is stable under
all flips. The law above is the first half, "deficient implies null". There is also a second half.

Identify two opens if they cannot be shown to differ in measure. This is again a σ-congruence, and
it gives the *weak random part* (`weakRan`), a nonempty sublocale inside the random part. An open
contains it exactly when it is not of less than full measure (`weakRan_le_openSub_iff`).

**Theorem** (`not_null_iff`). Suppose the first half holds. Then a stable sublocale is *not* null
exactly when all its open neighbourhoods contain the weak random part.

So the random part splits in two. The larger one is what an open of full measure must contain. The
smaller one is what each neighbourhood of a region must contain as soon as the region is known not
to be null. Classically they are equal. For coins, that their neighbourhoods agree is excluded middle (`full_em`), and that their
listed neighbourhoods agree is Markov's principle (`listed_full_iff`).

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

* Joins in the quotient of a σ-frame need a representative for each term of a sequence. What this
  costs, and which quotients have joins without it, has not been examined.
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
| [WeakRandom.lean](../LocaleLean/Constructive/WeakRandom.lean) | The weak random part and the second half of the law |
| [ExitStrategy.lean](../LocaleLean/Constructive/ExitStrategy.lean) | Strategies and the zero-one law |
| [Located.lean](../LocaleLean/Constructive/Located.lean) | When finite sets of maps suffice |
| [Principles.lean](../LocaleLean/Constructive/Principles.lean) | LPO, Markov's principle, partial numbers |
| [FiniteExit.lean](../LocaleLean/Constructive/FiniteExit.lean) | From strategies to finite sets of maps |
| [CoinFrame.lean](../LocaleLean/Constructive/CoinFrame.lean) | Coin sequences and the fair law |
| [CoinPoints.lean](../LocaleLean/Constructive/CoinPoints.lean) | Absence of points |
| [Kolmogorov.lean](../LocaleLean/Constructive/Kolmogorov.lean) | Kolmogorov's zero-one law |
| [UniformExit.lean](../LocaleLean/Constructive/UniformExit.lean) | Finite sets of flips and partial numbers |
| [ListedOpen.lean](../LocaleLean/Constructive/ListedOpen.lean) | Listed opens, located measure, LPO |
| [Prices.lean](../LocaleLean/Constructive/Prices.lean) | Covering, fullness and the dichotomy for coins |
| [Compare.lean](../LocaleLean/Constructive/Compare.lean) | Agreement with the classical notions |
