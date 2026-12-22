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
`LocaleLean/Constructive` except the comparisons with the classical definitions and with Cantor
space and the model on the real line, and the shared results listed in the script.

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
| The law of Hewitt and Savage, for regions stable under exchanging neighbouring coins | yes |
| The zero-one law for regions sent into themselves by dropping the first $k$ coins | yes |
| The zero-one law for the two-sided shift, and for any rules that move coins far away | yes |
| All of these laws for biased coins, with any bias given by its binary digits | yes |
| The zero-one law for infinite measures, by strategies that start in a part of bounded measure | yes |
| Poincaré's recurrence theorem for opens and a finite measure, on the whole random part | yes |
| A region with neighbourhoods of measure zero on each part of bounded measure has one as a whole | equivalent to countable multiple choice, given excluded middle and unique choice |
| A region that is null on each part of bounded measure is null | equivalent to finite multiple choice, given excluded middle and unique choice |
| Random coins have no points | yes |
| The space of random coins is a σ-frame | yes |
| The space of coin sequences is fitted | equivalent to "every proposition is listed", given countable multiple choice; with countable choice this is Kripke's schema |
| The same with listed opens; its random part is fitted and has no points | yes |
| All of these laws with listed opens | yes |
| A stable region that is not null contains the random part | with listed opens, equivalent to Markov's principle (for listed propositions); with all opens, to excluded middle |
| An open of the space of coins is determined by its sequences | equivalent to the fan theorem |
| Every quotient of a σ-frame has countable joins | equivalent to countable multiple choice, given excluded middle and unique choice |
| Every quotient embeds in a σ-frame with a universal property | yes; the property uses unique choice |

## The audit

These were the uses of choice in the original results.

| Result | Where choice entered | Outcome |
|---|---|---|
| `SigmaFrame`, `SigmaSublocale`, `pullback_sInf` | nowhere | nothing to do |
| `pullback_sup`, `pullback_closedSub` | Mathlib's `Order.Coframe.toDistribLattice` | removed |
| `densestSub` | the `grind` tactic | removed |
| `covers_iff` | proof by contradiction, and an enumeration taken from `Countable` | essential as stated, restated below |
| `σSup` on quotients, `DownSetSigma`, `FreeσFrame` | representatives for a sequence of classes | restated below for quotients; not needed here for the other two |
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

### Infinite measures

A measure with values in the lower reals may be infinite. Suppose the space is the union of an
increasing sequence of opens $V_0\le V_1\le\cdots$ of bounded measure (`Exhaustion`). Then

* a region is *locally null* if its part in each $V_i$ has arbitrarily small neighbourhoods;
* it is *locally deficient* if inside some $V_i$ it misses a definite amount of measure;
* $U$ is *left locally* if for each $V_i$ there are strategies that start in $V_i$, leave $U$, and end
  in arbitrarily small opens.

A strategy that starts in $V$ and ends in $W$ exists exactly when the part of $V$ that stays in $U$
forever is inside $W$ (`core_inf_le_openSub_iff`). Hence, without choice:

**Theorem** (`Exhaustion.zero_one_iff`). Every stable locally deficient region is locally null
exactly when every open that misses measure in some $V_i$ is left locally.

The random part exists too, and its open neighbourhoods are the opens of full measure in each $V_i$
(`Exhaustion.ran_le_openSub_iff`).

What is new for infinite measures is that maps can carry everything off to infinity. Take a sequence
of copies of a space with a law of total measure one, and add up the measures. Let maps with a
zero-one law act inside the copies, together with maps that move the copies.

**Theorem** (`copies_zero_one_iff`). If it is decidable which copies are sent to which, the zero-one
law holds exactly when every copy is sent to every other copy.

For coins with a place in $\mathbb Z$ this gives three statements, all for arbitrary regions:

* With flips and all translations, a stable locally deficient region is locally null
  (`placed_zero_one`), and strategies for leaving exist (`placed_exits`).
* With flips and the translations by numbers $\ge 0$ this fails (`placed_forward_fails`). The region
  to the right of zero is sent into itself, and nothing leaves it.
* With the same maps, it holds for regions *equal* to their inverse images
  (`placed_forward_invariant`). So the maps are ergodic. They are not recurrent.

#### Recurrence

What does it mean without choice that nothing is carried off to infinity? Let $T$ be a map, acting on
opens by inverse image. Call $T$ *recurrent* on a region $R$ if each open $V$ with $TV\le V$ is equal to
$TV$ on $R$ (`Recurrent`).

**Theorem** (`recurrent_iff`, `Recurrent.returns_forever`). $T$ is recurrent on $R$ exactly when on
$R$ each open $U$ is covered by $\bigvee_{n\ge1}T^nU$. Then all of $R$ inside $U$ returns to $U$
infinitely often:

$$R\cap U\ \le\ \bigwedge_N\ \bigvee_{n\ge N}T^nU .$$

**Theorem** (`recurrent_of_preserves`). If $T$ preserves a finite measure, then $T$ is recurrent on
its random part.

This is Poincaré's theorem for opens. The proof is one line: $V$ and $TV\le V$ have the same bounded
measure, so they are equal on the random part. The usual statement has an exceptional null set for
each $U$. Here there is none, and the same region works for all opens at once, however many there
are. An example is dropping coins one by one (`coins_recurrent`).

For an infinite measure the step from equal measure to equality fails, since an infinite summand
cannot be cancelled. Moving one step to the right in $\mathbb Z$ is not recurrent
(`placed_not_recurrent`). This is how the failure of the zero-one law above looks for one map.

#### From the parts to the whole

Is a locally null region null? The usual proof takes a small open around each part and joins them.
The measure of the join is no problem: opens of measure at most $2^{-s-1}, 2^{-s-2},\ldots$ have a
join of measure at most $2^{-s}$ (`small_σSup`). But picking the opens is a choice. The price is
again a multiple choice principle, as for [joins in quotients](#the-exact-price). Assume
excluded middle and unique choice, but no other choice.

* If each part of the region has a neighbourhood of measure *zero*, then having one for the whole
  region costs exactly countable multiple choice (`zeroGlues_iff`). Candidates of measure zero can
  be joined, so hereditarily countably many of them are as good as one.
* If each part has arbitrarily small neighbourhoods, then having them for the whole region costs
  exactly *finite* multiple choice: each sequence of nonempty sets has a sequence of finite nonempty
  subsets (`nullGlues_iff`). Finitely many candidates can be met. Countably many small ones can
  be neither joined nor met.

In the literature, multiple choice usually means the version with finite subsets.

*Why the first is needed.* For sets $A_0, A_1, \ldots$ take one copy of the space of subsets of
$\bigcup_n A_n$ for each $n$, with all the measure of a copy on the empty set. Let the region in copy
$n$ consist of the sets that contain all of $A_n$. For the first $N$ copies there is a neighbourhood
that misses the empty sets, given by one element of each of $A_0,\ldots,A_{N-1}$. A neighbourhood of
the whole region that is not too large misses the empty set in every copy. The elements that are
pivotal for it form a hereditarily countable set that meets every $A_n$.

*Why the second is needed.* Now let the measure of a copy be that of a random subset, with one fair
coin for each element of all $A_n\times\mathbb N$. These coins are not listed, and the measure is a
supremum over finite sets of coins (`coins`). Containing $(a,0),\ldots,(a,t-1)$ has probability
$2^{-t}$, so the region is null on the first $N$ copies. A neighbourhood of the whole region of measure
at most $\frac12$ gives in copy $n$ an open $W_n$ of measure at most $\frac12$. Two facts about the
influence of single coins turn $W_n$ into a finite subset of $A_n$:

* At most $4^k$ coins can raise the measure of $W_n$ by more than $2^{-k}$, on the grid of multiples
  of $2^{-k}$, when they are turned to heads (`matters_le`). A sum of $K$ coins with values $\pm1$ has
  variance $K$, so $W_n$ cannot be correlated with too many of them.
* Some coin of $A_n\times\mathbb N$ does so for some $k$ (`exists_matters`), because $W_n$ contains a
  finite subset of $A_n\times\mathbb N$ and does not have measure one.

For the first $k$ that occurs, the coins of $A_n\times\mathbb N$ with this influence form a finite
nonempty set. No coin has been named: the set is found from the measure alone. This is where the
additivity of the measure enters the price. For joins and for measure zero the price is a set of
candidates that may be infinite, and for small opens it has to be finite.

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

### Rearranging coins

**Theorem** (`exchangeable_zero_one`). Let $Z$ be any sublocale of this space that is stable under
exchanging the coins $k$ and $k+1$, for each $k$. If $Z$ is deficient, then $Z$ is null.

This is the law of Hewitt and Savage for arbitrary regions. Again the neighbourhoods are explicit, but
flips no longer make the first $n$ coins independent of the rest. An average does this instead. Let
$W$ be an event of the first $n$ coins, and let $S$ be the set of sequences for which every
rearrangement of the first $Kn$ coins is in $A$. Then $S$ treats the $K$ blocks of $n$ coins alike, so
$\mu(W\cap S)$ does not change if $W$ is asked of another block, or of an average over all blocks. By
the usual computation of a variance this average is close to $\mu(W)$, and

$$
\mu(W\cap S)\le\mu(W)\,\mu(S)+\frac{1}{\sqrt K}
$$

(`mixing`). As before, a word $w$ in $U$ decides how many coins are rearranged, now with $K$ growing so
fast that all errors together are at most $2^{-r}$. So

$$
\mu(\text{new})\le\mu(U)\,\mu(A)+2^{-r}
$$

for any $r$ chosen in advance (`AtMost.improveSwap`), and repeating this gives small neighbourhoods.
Every open of less than full measure can be left by rearranging coins, with a strategy
(`exits_perms`).

Opens need not be decidable, so one cannot ask for the first moment at which a sequence enters $U$. The
bound is a comparison of integers, however, which is decidable. For its proof one may
therefore assume that finitely many words have been decided (`not_not_decides`).

### Dropping coins

**Theorem** (`shift_zero_one`). Let $k>0$, and let $Z$ be any sublocale of this space that is sent into
itself by dropping the first $k$ coins. If $Z$ is deficient, then $Z$ is null.

So the one-sided shift is ergodic for arbitrary regions. This is the easiest of the three laws. After
dropping $kn$ coins, being in $A$ is exactly independent of the first $n$ coins. The only care needed
is that a sequence has many initial words in $U$, and must not get a new chance to be in $A$ with
each of them. So for a word of length $n$ one asks to be in $A$ after dropping $km$ coins for every
$m\le n$. The bounds multiply without error (`AtMost.improveShift`).

The proofs have the same form. For a word $w$ in $U$, take a condition that keeps $Z$ inside
$A$, gets stronger as $w$ grows, and does not depend on $w$.

| Maps | Condition for a word of length $n$ | Dependence on the first $n$ coins |
|---|---|---|
| flips | in $A$ after any flip of the first $n$ coins | none |
| exchanges | in $A$ after any rearrangement of the first $Kn$ coins | at most $1/\sqrt K$ |
| dropping $k$ coins | in $A$ after dropping $km$ coins, for $m\le n$ | none, at the first $n$ that counts |
| rules that move coins far away | in $A$ under $2t$ rounds of $4t^2$ rules | at most $1/t$ |

### Rules that move coins far away

A one-to-one rule $\sigma:\mathbb N\to\mathbb N$ turns a sequence $x$ into $x\circ\sigma$. This is a map of
the space of coin sequences (`reindex`), and it need not be invertible.

**Theorem** (`wandering_zero_one`). Suppose that for each $N$ there is given a one-to-one rule that sends
the first $N$ places to other places. Let $Z$ be any sublocale of the space that is sent into itself by
these rules. If $Z$ is deficient, then $Z$ is null.

**Theorem** (`two_sided_zero_one`). Index the coins by the integers. If $Z$ is sent into itself when all
coins move by a fixed $z\ne0$, and $Z$ is deficient, then $Z$ is null.

In the two-sided shift no coin is ever dropped, and nothing makes the first $n$ coins exactly
independent of the rest. An average works again. Choose rules that send the first $n$ places to many
disjoint sets of places. The translates of an event $W$ of the first $n$ coins are then independent.

What is missing is a set that treats these translates alike. For rearrangements there was one. For
other rules there is none in general, but there is one approximately. Let $S_i$ be the part of $A$ that
stays in $A$ under $i$ rounds of the chosen rules. The numbers $\mu(S_i)$ decrease, so among $2t$ rounds
there is one in which the drop is at most $1/2t$. For that $i$,

$$
\mu(S_i\cap W)\le\mu(S_{i+1}\cap\sigma^{-1}W)+\mu(S_i)-\mu(S_{i+1})
$$

for each of the rules, and the average over the rules gives
$\mu(S_i\cap W)\le\mu(S_{i+1})\,\mu(W)+1/t$ (`rounds_indep`).

Which round is the right one depends on $A$, and it is not computed. It does not have to be. The
neighbourhood uses the last $S_i$, which is inside all the others, and the number of rounds is fixed in
advance. No condition such as amenability is used, because the measures of the $S_i$ only have to
decrease.

The rules $i\mapsto i+kN$ drop coins, so this also covers the one-sided shift, but with an error that
the direct proof does not have. The law of Hewitt and Savage is also a case. Exchanges of neighbours
compose to the cycle that moves the first $M$ places up by one and place $M$ to the front, and the
$N$th power of the cycle with $M=2N$ moves the first $N$ places up by $N$ (`le_pullback_farCycle`).

Flips are not rules of this kind. They change coins, and for biased coins they do not keep the law.

### Biased coins

Cut a sequence of fair coins into blocks of $k$ coins and compute one new coin from each block. The new
coins are independent (`chances_snoc`), and heads can have any chance $a/2^k$ (`heads_below`).

**Theorem** (`block_wandering_zero_one`, `block_two_sided_zero_one`, `block_shift_zero_one`,
`block_exchangeable_zero_one`). The laws for rules that move coins far away, for both shifts and for
exchanges of neighbours hold for these coins, for arbitrary sublocales.

Nothing is counted again. The laws pass along the map $f$ from fair coins to biased coins. Let $Z$ be
a deficient region of biased coins that the rules send into itself. Then $f^{-1}Z$ is deficient, and
the same rules for blocks send it into itself, so it is null.

It remains to see that $Z$ is null. The small neighbourhoods $V$ of $f^{-1}Z$ need not have the form
$f^{-1}W$, and there are no points with which to look for $W$. But $f$ is *proper*: there is a largest open
$f_*V$ with $f^{-1}(f_*V)\le V$, and

$$
f_*(V\vee f^{-1}U)=f_*V\vee U,\qquad f_*\Bigl(\bigvee_nV_n\Bigr)=\bigvee_nf_*V_n
\quad\text{for increasing }V_n.
$$

From these two rules it follows that $f_*V$ is a neighbourhood of $Z$ whenever $V$ is a neighbourhood of
$f^{-1}Z$ (`IsProper.rel_top`). Here $Z$ is any sublocale. It need not be closed, or fitted.

Every map of the space of coins that computes each new coin from finitely many old ones is proper
(`Code.isProper`). So these laws hold for all images of fair coins under such maps, as long as the
rules for the new coins come from suitable rules for the old ones (`IsProper.zero_one`).

#### Any bias

Finitely many fair coins only give chances $a/2^k$. For another bias $p$, such as $1/3$, let
$q_0q_1\ldots$ be the binary digits of $p$. Write the fair coins into a table with infinitely many rows
and compare row $i$ with $q$. The first place where they differ decides new coin $i$: it is heads if
the row is below $q$.

**Theorem** (`biasLaw_cylinder`). The new coins are independent, and heads has chance $p$. More exactly,
let $h_T$ and $t_T$ be the numbers of words of length $T$ that are below and above the first $T$
digits. The chance that the coins begin with a given word is the increasing limit of the products
of the $h_T/2^T$ and $t_T/2^T$ for its letters. For the digits $0101\ldots$ the chance of heads is one
third (`biasLaw_third`).

**Theorem** (`biased_wandering_zero_one`, `biased_shift_zero_one`, `biased_two_sided_zero_one`,
`biased_exchangeable_zero_one`). The same laws as before hold for these coins, for arbitrary
sublocales.

A row that agrees with $q$ for ever decides nothing. So the map $f$ is not a map of the whole space. It
is defined on the meet $D$ of the opens $D_i$ where row $i$ is decided, and the argument above does not
apply as it stands. Two things repair it.

*The inverse image is still a sublocale.* It is given by the congruence generated by $\top\equiv D_i$
and by $f^{-1}U\equiv f^{-1}V$ for the pairs that $Z$ identifies (`AlmostMap.preimage`). It lies inside
$D$. The rules for the old coins move whole rows. They have to match the rules for the new coins only
on $D$ (`moves_agree`).

*The map is proper outside a small open.* Read row $i$ for $s+i+1$ steps and no longer. This gives a
proper map $g$. It agrees with $f$ outside the open $G$ where some row is still undecided, and $G$ has
measure at most $\sum_i 2^{-(s+i+1)}=2^{-s}$ (`small_ties`). If $V$ is a neighbourhood of $f^{-1}Z$ then
$g_*(G\vee V)$ is a neighbourhood of $Z$, and its measure is at most the measure of $V$ plus $2^{-s}$
(`AlmostMap.null`). So $Z$ is null if $f^{-1}Z$ is.

#### Flips of biased coins

A flip changes the law of a biased coin, so the proof of Kolmogorov's law does not carry over. The law
does.

**Theorem** (`Code.le_pullback_of_change`). A region that is stable under flips of finitely many coins
is sent into itself by every map that changes finitely many coins, whatever these changes depend on.
The map need not have an inverse.

Such a map does the same as some flip on each cylinder of long enough words. Which flip it is depends
on the word. Two opens are identified by a congruence as soon as their parts in finitely many
cylinders that cover the space are, so stability can be checked on one cylinder at a time. No points
are used.

Exchanging two neighbours is such a map: it does nothing where the coins are equal, and flips both where
they differ. So a region that is stable under flips is stable under exchanges
(`stable_swaps_of_flips`), and exchanges do keep the law. This gives Kolmogorov's law for biased
coins from the law of Hewitt and Savage (`biased_tail_zero_one`, `block_tail_zero_one`).

### Points

**Theorem** (`random_pointless`). The random part of the fair law has no points.

The words that miss a given point have full measure together. The proof does not produce the
coin sequence of the point, which would need a choice at each coin.

### The same space as before

The rest of the library uses the open sets of `ℕ → Bool` with the product measure. The space here is
the same one, by a proof that uses classical logic
([Cantor.lean](../LocaleLean/Constructive/Cantor.lean)). Send an open $U$ to the set of sequences
that have an initial word in $U$.

| Here | In the rest of the library | Result |
|---|---|---|
| `CoinOpen`, and also `ListedCoins` | open sets of `ℕ → Bool` | `cantorIso`, `listedIso` |
| the fair law, which counts words | `cantorValuation` | `fair_lt`, `fair_eq` |
| the random part | `Random.ran cantorValuation` | `ran_rel_iff` |
| `RandomCoins`, and also `ListedRandom` | `RandomOpens` | `randomIso`, `listedRandomIso` |
| flips by a finite word | flips of a finite set of coins | `sequences_flips`, `exists_flipped` |
| exchanging two neighbouring coins | the same | `sequences_swaps` |
| dropping the first coins | the same | `sequences_shifts` |
| reading the coins by a rule | the same | `sequences_reindex` |

So the results of this page are about Simpson's example. In particular the
zero-one laws for arbitrary sublocales of Cantor space follow from the laws proved without choice
(`finite_flips_zero_one`, `exchange_zero_one`, `drop_zero_one`, `slide_zero_one`). The library already
had proofs for regions of the random space, through uniqueness of the invariant law.

### What the sequences see

One step of the comparison has a price of its own: that nothing is lost when an open is replaced by
its sequences. The *fan theorem* says that if each sequence has an initial word in a set $A$ closed
under extension, then for some $m$ all words of length $m$ are in $A$.

**Theorem** (`hasPoints_iff_fan`). Opens of the space of coins are determined by their sequences
exactly when the fan theorem holds.

For listed opens it is the fan theorem for listed sets (`listedHasPoints_iff_fan`), and with countable
choice the one for decidable sets (`listedFan_iff`).

The fan theorem was a principle for Brouwer. It is known to fail if every sequence is
computable: there is then a decidable set of words that each sequence meets, although it leaves out
words of every length. (This is not proved here.) The space of coins with its opens, its fair law
and the zero-one law does not notice. In that setting the open generated by such a set contains all
sequences and is still not the whole space.

That Cantor space has enough points exactly when the fan theorem holds is known, see
[nLab](https://ncatlab.org/nlab/show/Cantor+space).

## Joins in a quotient

The opens of a sublocale are classes of opens of the space. To join a sequence of classes one
picks a representative of each and joins those. The result does not depend on the
representatives, but picking them all at once is a use of countable choice.

### Quotients that need nothing

If each class has a *canonical* representative, nothing is picked, and the canonical
representatives form a σ-frame (`Rep`, `Rep.proj`). Open sublocales have them ($x\wedge U$), and so
do closed ones ($x\vee U$). There is one more general reason.

**Theorem** (`Base.repOf`). Suppose the space has a countable base, listed once and for all. Then
the class of $x$ is represented by the join of all basic opens that lie below $x$ up to the
congruence.

This needs the congruence to be *compatible*: if $a$ is below $b$ up to the congruence as soon as
a proposition $p$ holds, then the part of $a$ where $p$ holds is below $b$. Excluded middle makes each
congruence compatible (`Base.compatible_of_em`). For the random part and the weak random part of
the fair law it is proved outright (`compatible_ran`, `compatible_weakRan`).

So `RandomCoins` is an actual σ-frame, obtained without choice, and it has no points
(`randomCoins_pointless`). Before, this could only be said about points of the coin space that
respect the congruence.

### The repair

For any congruence $Z$ on $X$ there is a σ-frame `Completion Z` and a homomorphism `eta Z` from
$X$ that identifies exactly what $Z$ identifies (`eta_eq`). It is built inside the frame of ideals
of $X$ that are closed under $Z$, by closing the principal ideals under countable joins.

**Theorem** (`Completion.exists_unique_lift`). Each homomorphism from $X$ that respects $Z$
factors through `Completion Z` in exactly one way.

The proof uses *unique choice*: a relation that relates each $a$ to exactly one $b$ is a function.
Most constructive foundations accept this. Lean gets it only from `Classical.choice`, so it is
stated as a hypothesis.

So the quotient always exists in the category of σ-frames. What may fail is that its members are
classes. They are exactly when sequences of classes have joins (`eta_surjective_iff`).

### The exact price

Call a set *hereditarily countable* if it can be built from the empty set and one-point sets by
unions of sequences. Without choice such a set need not be countable, since a countable union of
countable sets need not be.

*Countable multiple choice* says: for each sequence of nonempty sets $A_n$ there is a hereditarily
countable set that meets every $A_n$. Countable choice gives exactly one member of each $A_n$, and
this principle allows many.

**Theorem** (`quotientsComplete_iff`). Assume excluded middle and unique choice, but no other
choice. Then all quotients of σ-frames have countable joins exactly when countable multiple
choice holds. The same principle says that the image of every homomorphism of σ-frames is closed
under countable joins (`imagesClosed_iff_quotientsComplete`).

*Multiple choice gives joins.* Take $A_n$ to be the set of representatives of the $n$-th class.
Join the representatives in the given set, following its construction. A join is unique, so
the steps need only unique choice. This half does not use excluded middle.

*Joins give multiple choice.* Let $E$ be the disjoint union of the $A_n$, and let $X$ be the σ-frame
of sets of subsets of $E$ generated by "contains $e$". Map $X$ to sets of subsets of $\mathbb N$ by
forgetting everything about $e$ except its index. The elements of $A_n$ all have the same image,
"contains $n$". If the image is closed under joins, some $S$ in $X$ maps to "is not empty". Call $e$
*pivotal* for $S$ if adding $e$ to some set outside $S$ puts it into $S$. The pivotal elements of
any member of $X$ form a hereditarily countable set (`Contains.pivotal`), and those of this $S$
meet every $A_n$ (`exists_pivotal`).

What this says about the structure:

* This price differs in kind from the others on this page. They are fragments of excluded middle,
  and this one is a fragment of choice that remains when excluded middle is assumed.
* Choosing between finitely many representatives is free, since they can all be joined. The same
  holds for hereditarily countable sets of representatives (`multipleChoice_of_countable`). The
  principle is about classes that have no such set of representatives.
* A countable base removes the price, given excluded middle and unique choice
  (`eta_surjective_of_base`). The spaces at risk are those without one. The space $X$ in the
  second half of the proof has a generator for each element of $E$.

### Related work

Ciraulo's [σ-locales in Formal Topology](https://arxiv.org/abs/1801.09644) assumes countable choice
throughout. For algebras with infinitary operations in general, Blass (*Words, free algebras, and
coequalizers*, 1983) showed that free algebras with equations can depend on choice, as described in
[a later paper](https://arxiv.org/abs/2005.14240) that builds some of them without it. σ-frames are
a favourable case because they embed in frames of ideals. We have only seen Blass's paper through
such descriptions, and have not found the equivalence above in print, but the search was short.

## Fitted spaces

A space is *fitted* if each sublocale is the meet of its open neighbourhoods. The outer
measure of the library assumes this. The results above avoid it, because lower reals define the random part
directly. The question remains whether the space of coins is fitted.

### Regular opens

Say that $V$ is *well inside* $U$ if some open is disjoint from $V$ and covers the space together
with $U$. An open is *regular* if it can be reached from opens well inside it by countable joins,
which may be nested.

**Theorem** (`Regular.fittedAt`, `fittedAt_iff`). If $U$ is regular, its closed complement is the
meet of its open neighbourhoods. In a normal space the converse holds.

It is enough to know this for closed complements (`isFitted_iff`). Regular opens are closed under
finite meets and countable joins, and complemented opens are regular. This gives a class of spaces
that needs no assumption:

**Theorem** (`isFitted_generated`). A space generated by complemented opens is fitted.

### The price for all opens

Coin sequences have a base of complemented opens. The theorem does not apply to them directly,
because the space also has an open "everything if $p$" for each proposition $p$.

Consider the space with a single point. Its opens are the propositions. For $V$ to be well inside
$p$ means that $\neg V$ or $p$ holds. Call $p$ *semidecidable* if some search succeeds exactly when $p$
is true. *Kripke's schema* says that every proposition is semidecidable.

**Theorem** (`isFitted_truth_iff_kripke`, `isFitted_coin_iff_kripke`). Assume countable choice. Then
the one-point space is fitted exactly when Kripke's schema holds, and so is the space of coin
sequences.

The schema implies fittedness without countable choice (`KripkeSchema.isFitted_coin`), and the two
spaces are fitted under the same conditions without it (`isFitted_coin_iff`). Any fitted space with
a point and an open for each proposition would give the same (`isFitted_truth_of_point`). So the
price belongs to the point and has nothing to do with coins.

Kripke's schema comes from Brouwer's idea of a creating subject, who proves a true statement at some
stage. It is not one more step on the ladder from Markov's principle to excluded middle:

**Theorem** (`em_iff_lpo_and_kripke`). Excluded middle is equivalent to LPO together with Kripke's
schema.

LPO decides every search, and the schema turns every proposition into a search. The other
prices on this page measure how much a search can be decided. This one asks whether there is
anything beyond searches.

### How much choice this needs

A search is a sequence, and finding one search for each term of a sequence is a use of countable
choice. The notion without this defect is a *listed* proposition: one that can be generated from
truth and falsity by countable joins and finite meets (`ListedProp`). With countable choice these are
the semidecidable ones (`listedProp_iff_semidecidable`).

**Theorem** (`isFitted_truth_iff_allListed`). Assume countable *multiple* choice. Then the one-point
space is fitted exactly when every proposition is listed.

This is the same principle that gives joins in quotients. "If every proposition is listed, then the
point is fitted" needs no choice at all (`AllListed.isFitted_truth`).

Some choice is needed for the converse. The reason is a model. In the logic of sheaves on a space
$T$, a proposition is an open of $T$, and a statement is true if it holds locally.

* If $T$ is metrizable, each open is a union of a sequence of opens whose closures it contains. So
  each proposition is regular, and the one-point space is fitted.
* If $T$ is the real line, truth and falsity are constant on connected pieces, and countable
  joins keep it so. Only truth and falsity are listed, and the half-line $(-\infty,0)$ is not.

**Theorem** (`line_model`). Both facts hold, for the two statements translated into this logic.

The translation is written out by hand in
[LineModel.lean](../LocaleLean/Constructive/LineModel.lean). That it is the right one is standard,
but it is not proved in Lean. So fittedness alone does not say that propositions come from searches.
It says that each proposition $p$ is reached by countable joins, perhaps nested, from propositions
$v$ for which "$v$ is false, or $p$ is true" is known.

### Listed opens are enough

**Theorem** (`Listed.regular`). The space of coins is fitted at each listed open.

One can also keep only the opens generated by words, under finite meets and countable joins. The
space `ListedCoins` with these opens is fitted (`isFitted_listedCoins`). So is its random part
`ListedRandom` (`isFitted_listedRandom`), which is not empty (`listedRandom_ne`). It is generated by
the words among the random coins. Whether each of its opens comes from an open of `ListedCoins` is
again a question of choosing representatives.

**Theorem** (`listedRandom_pointless`). `ListedRandom` has no points.

A point is here a map to the propositions generated by countable joins from truth and falsity
(`ListedTruth`). The words that miss a point have full measure together, and since the point only
gives answers of this kind, their union is again an open of `ListedCoins`.

So a fitted, nonempty space of random coins without points exists without choice. The
trouble came from giving σ-frames more opens than countable joins can produce: the one-point space
has all propositions as opens, although countable joins only reach the listed ones.

### The zero-one law with listed opens

Flips of coins send words to words, so they act on `ListedCoins`, and the fair law restricts to it.

**Theorem** (`listed_tail_zero_one`). A sublocale of `ListedCoins` that is stable under flipping
finitely many coins and has less than full measure is null.

The proof is the one above. It has to be checked that the improved neighbourhoods are generated by
words. They contain a word $w$ of $U$ only "if $w$ is in $U$", and this is a listed proposition when
$U$ is a listed open (`listed_mem`), because a cover of $w$ is found at some finite depth.

Fittedness now gives something new. In a fitted space a sublocale contains the random part exactly
when all its open neighbourhoods have full measure (`ran_fairListed_le_iff`). So the second half of
the law can be stated as it is classically, without the weak random part:

**Theorem** (`listed_second_half_iff`). The statement "every stable sublocale of `ListedCoins` that is
not null contains the random part" is equivalent to Markov's principle for listed propositions.

With countable choice this is the usual Markov's principle (`listedMarkov_iff`). For the space with all
opens the same statement is excluded middle (`second_half_em`). The regions in the theorem are
arbitrary. Only the opens are restricted.

#### The other actions

**Theorem** (`gen_iff`). An open $U$ is listed exactly when "$w$ is in $U$" is a listed proposition for
each word $w$.

So whether a construction leaves the listed opens can be checked at one word at a time, and all
constructions used for coins stay inside: reading by a rule, the map to biased coins, the open
where some row is undecided, and the largest open $f_*V$ with inverse image inside $V$.

**Theorem** (`fairListed_wandering`, `biasListed_wandering`). With listed opens the zero-one law for
rules that move coins far away holds for fair coins and for coins with any bias given by its digits.

From this property of a law alone follow the laws for both shifts, for exchanges of neighbours and
for flips (`WanderingLaw.shift`, `WanderingLaw.two_sided`, `WanderingLaw.exchangeable`,
`WanderingLaw.tail`).

**Theorem** (`second_half_iff`). For each of these actions, "every stable sublocale that is not null
contains the random part" is equivalent to Markov's principle for listed propositions.

The price does not depend on the action, for two reasons. The proof of the second half from the first
only asks whether the measure of an open exceeds a fraction, which is a listed proposition. In the
other direction, take the open that is the whole space if $p$ holds. Every map of the space keeps it
(`map_constListed`), so it is stable whatever acts.

### Related work

The schema and its history are described at [nLab](https://ncatlab.org/nlab/show/Kripke%27s+schema).
That it turns LPO into excluded middle is known, see for example Forster,
[Church's Thesis and Related Axioms in Coq's Type Theory](https://arxiv.org/abs/2009.00416). The
equivalence with fittedness did not turn up in a short search.

## What is missing

* The rest of the library still uses the quotient whose joins pick representatives. It has not
  been moved to canonical representatives or to `Completion`.
* That countable multiple choice cannot be proved without choice, and that it is weaker than
  countable choice, are not shown here.
* `quotientsComplete_iff` assumes excluded middle. Whether joins in quotients give multiple choice
  without it is open here.
* The correctness of the translation in `LineModel.lean` is not proved in Lean.
* The bias of a coin is given by its binary digits. Without choice a real number need not have a
  sequence of digits, and a bias given in another way is not treated.
* For infinite measures there is only the general law and copies of a space with a finite law. The
  equivalence with "ergodic and recurrent" for one map (`exits_iff_ergodic_and_conservative`) is
  classical. It is not shown that the recurrence of opens used here (`Recurrent`) agrees with the
  usual one.
* Does the law for invariant regions of one map give the law for stable ones? For opens it does
  (`open_zero_one`). For other regions $Z$ the usual proof passes to the union of the preimages
  of $Z$, and has to bound its measure. This takes a neighbourhood of each preimage that is
  nearly as small as possible, so it seems to need both a choice and measures known from above.
* Finite multiple choice implies countable multiple choice, given excluded middle and unique choice
  (`multipleChoice_of_finite`). That the converse fails is not shown here.

Apart from the short searches on quotients, on Kripke's schema and on the fan theorem, no literature
search has been made for this page, so nothing here is claimed to be new.

## Lean files

| File | Contents |
|---|---|
| [Truth.lean](../LocaleLean/Constructive/Truth.lean) | The opens of a point |
| [Covers.lean](../LocaleLean/Constructive/Covers.lean) | The covering law and its classical form |
| [LowerReal.lean](../LocaleLean/Constructive/LowerReal.lean) | Dyadic lower reals, addition, cancellation |
| [LowerValuation.lean](../LocaleLean/Constructive/LowerValuation.lean) | Valuations, the random part, null sublocales |
| [WeakRandom.lean](../LocaleLean/Constructive/WeakRandom.lean) | The weak random part and the second half of the law |
| [ExitStrategy.lean](../LocaleLean/Constructive/ExitStrategy.lean) | Strategies and the zero-one law |
| [InfiniteExit.lean](../LocaleLean/Constructive/InfiniteExit.lean) | The zero-one law and the random part for infinite measures |
| [Copies.lean](../LocaleLean/Constructive/Copies.lean) | Copies of a space: the law holds iff all copies are reached; coins with a place |
| [Recurrence.lean](../LocaleLean/Constructive/Recurrence.lean) | Recurrence in terms of opens; Poincaré's theorem on the random part |
| [LocalNull.lean](../LocaleLean/Constructive/LocalNull.lean) | From null on each part to null: what is enough, and the price for measure zero |
| [UnlistedCoins.lean](../LocaleLean/Constructive/UnlistedCoins.lean) | Fair coins for the elements of a set that is not listed |
| [Influence.lean](../LocaleLean/Constructive/Influence.lean) | Few coins have a large influence, and some coin has one |
| [GluePrice.lean](../LocaleLean/Constructive/GluePrice.lean) | Gluing null regions is finite multiple choice |
| [Located.lean](../LocaleLean/Constructive/Located.lean) | When finite sets of maps suffice |
| [Principles.lean](../LocaleLean/Constructive/Principles.lean) | LPO, Markov's principle, partial numbers |
| [FiniteExit.lean](../LocaleLean/Constructive/FiniteExit.lean) | From strategies to finite sets of maps |
| [CoinFrame.lean](../LocaleLean/Constructive/CoinFrame.lean) | Coin sequences and the fair law |
| [CoinPoints.lean](../LocaleLean/Constructive/CoinPoints.lean) | Absence of points |
| [Kolmogorov.lean](../LocaleLean/Constructive/Kolmogorov.lean) | Kolmogorov's zero-one law |
| [Total.lean](../LocaleLean/Constructive/Total.lean) | Sums over words; the average over many blocks |
| [Exchangeable.lean](../LocaleLean/Constructive/Exchangeable.lean) | The zero-one law of Hewitt and Savage |
| [Shift.lean](../LocaleLean/Constructive/Shift.lean) | The zero-one law for dropping coins |
| [Code.lean](../LocaleLean/Constructive/Code.lean) | Maps that compute coins from finitely many coins; they are proper, and zero-one laws pass along proper maps |
| [Pick.lean](../LocaleLean/Constructive/Pick.lean), [Rounds.lean](../LocaleLean/Constructive/Rounds.lean) | Coins read at given places; many rounds of rules give near independence |
| [Wander.lean](../LocaleLean/Constructive/Wander.lean) | The zero-one law for rules that move coins far away; the two-sided shift |
| [Biased.lean](../LocaleLean/Constructive/Biased.lean) | Coins with bias $a/2^k$ |
| [Almost.lean](../LocaleLean/Constructive/Almost.lean) | Maps defined almost everywhere; inverse images; zero-one laws pass along them |
| [AnyBias.lean](../LocaleLean/Constructive/AnyBias.lean) | Coins with any bias given by its binary digits; bias one third |
| [FiniteChange.lean](../LocaleLean/Constructive/FiniteChange.lean) | Changes of finitely many coins are locally flips; Kolmogorov's law for biased coins |
| [ListedLaws.lean](../LocaleLean/Constructive/ListedLaws.lean) | All laws of coins with listed opens; the second half is Markov's principle for each action |
| [UniformExit.lean](../LocaleLean/Constructive/UniformExit.lean) | Finite sets of flips and partial numbers |
| [ListedOpen.lean](../LocaleLean/Constructive/ListedOpen.lean) | Listed opens, located measure, LPO |
| [Prices.lean](../LocaleLean/Constructive/Prices.lean) | Covering, fullness and the dichotomy for coins |
| [SplitQuotient.lean](../LocaleLean/Constructive/SplitQuotient.lean) | Canonical representatives; the space of random coins |
| [Completion.lean](../LocaleLean/Constructive/Completion.lean) | The completed quotient and its universal property |
| [QuotientJoins.lean](../LocaleLean/Constructive/QuotientJoins.lean) | Joins in quotients and countable multiple choice |
| [Regular.lean](../LocaleLean/Constructive/Regular.lean) | Regular opens, fitted and normal spaces |
| [Kripke.lean](../LocaleLean/Constructive/Kripke.lean) | Kripke's schema and fittedness of the point and of coins |
| [ListedSpace.lean](../LocaleLean/Constructive/ListedSpace.lean) | Coins with listed opens; a fitted random space without points |
| [ListedProp.lean](../LocaleLean/Constructive/ListedProp.lean) | Listed propositions; fittedness of the point with less choice |
| [ListedZeroOne.lean](../LocaleLean/Constructive/ListedZeroOne.lean) | The zero-one law with listed opens and Markov's principle |
| [LineModel.lean](../LocaleLean/Constructive/LineModel.lean) | Sheaves on the line: fitted, with unlisted propositions |
| [Fan.lean](../LocaleLean/Constructive/Fan.lean) | Opens as sets of sequences, and the fan theorem |
| [Cantor.lean](../LocaleLean/Constructive/Cantor.lean) | Agreement with Cantor space, its measure and its random part |
| [Compare.lean](../LocaleLean/Constructive/Compare.lean) | Agreement with the classical notions |
