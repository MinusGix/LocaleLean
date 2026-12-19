# When can one report support every accuracy?

Fix an observer $b:X\to B$ on an event algebra. For a question that
admits weaker answers, a single answer may work on the union of two
regions by being less informative than either of the original answers.
For example a later deadline works for both. This gives an **order
ideal** of good regions, closed downwards and under finite joins.
Closure under countable joins would amount to a further hypothesis.

For this class of questions there are two different universal tests.

* On a regular countably based σ-frame, promotion of increasing
  covers of the whole space is **equivalent to local compactness**.
* On a regular fitted measured base where this promotion holds,
  promotion after restriction to an event $D$ is **equivalent to
  local closedness of $D$** in the measured presentation. This second
  test has no countable basis or faithfulness hypothesis.

Both are checked. Together they connect the [answer table](ANSWER_TABLES.md)
problem with a class of [single-test acquisitions](PRICE_OBSERVERS.md).
They also explain why the ability to combine weaker answers changes
the problem substantially. For arbitrary binary covers of a faithful
finite fitted observer, the corresponding condition is instead a cover
by observable atoms of the ambient event algebra.

## Which restriction is being considered?

Assume $D$ as background information. An old report $U$ now justifies
an answer on $bU\wedge D$. An ideal $P$ is locally solvable on $D$
when $D$ belongs to

$$
j_b(P)=\{D\mid \exists (U_i)_{i\in\mathbb N},\
D\le b(\bigvee_i U_i),\quad \forall i,\ bU_i\wedge D\in P\}.
$$

This is the [task nucleus](TASK_LOCALE.md). For an array of ideals
$P_k$, its monotonicity gives

$$
j_b\left(\bigcap_k P_k\right)\ \subseteq\ \bigcap_k j_b(P_k).
$$

Call the converse at $D$ **promotion at $D$**. Equivalently, given
$U_{k,n}$ increasing in $n$, with $D\le b(\bigvee_n U_{k,n})$ for each
$k$, require a countable family of old reports $W_i$ covering $D$ with

$$
\forall i,k\ \exists n,\quad bW_i\wedge D\le bU_{k,n}.
$$

For one direction take the ideal of regions below a stage of a row.
For the other direction replace a cover by its successive finite
unions. This uses exactly the finite-join property. See
[`IdealPromotionAt`, `IncreasingAt`, `idealPromotion_iff` and `ideal_meets_iff`](../LocaleLean/Integration/IdealPromotion.lean).
All joins in these definitions are countable. An already specified
schedule is a different task with its own
[universal property](SOLUTION_ORDER.md).

## Whole-space promotion and compactness

In a frame, $W\ll U$ means every nonempty directed family with join
above $U$ has a member above $W$. We use the same definition via least
upper bounds in a σ-frame. With countable subcovers it is enough to
test increasing sequences. Extract countably many members with the
same join and take successive upper bounds inside the directed family.

A countable basis gives countable subcovers. By the
[one-question-per-basic-report argument](CERTIFICATION.md#promotion-for-a-class-of-questions),
promotion for increasing covers implies there is a single cover by
$W_i\ll 1$. In a regular σ-frame this suffices for local compactness.
If $V\prec U$, witnessed by $Z$ disjoint from $V$ with $Z\vee U=1$,
then $W_i\wedge V\ll U$. Add $Z$ to all members of a directed cover
of $U$ and apply $W_i\ll 1$. Decompose $U$ as a countable join of
such $V$ and intersect with all the $W_i$.

Conversely a locally compact frame with countable subcovers has a
countable cover by elements way below $1$. That cover works for
**every** increasing menu at once, with the stage allowed to depend
on the menu and the patch. See
[`wayBelow_iff`, `LocallyCompact.promotes` and `promotion_iff_locallyCompact`](../LocaleLean/Integration/LocalCompactness.lean).
For an embedding $b$, `ideal_iff_locallyCompact` gives the same criterion
for promotion of ideals at $1$.

Without a countable basis, full information in a faithful finite Boolean
algebra always has promotion on every event. Take in row $k$ a stage
missing less than $\varepsilon 2^{-k-1}$ of $D$. The intersection
of the stages covers most of $D$. A countable list of such choices
covers $D$, by faithfulness. [`boolean_deadlines`](../LocaleLean/Integration/IdealPromotion.lean)
even supplies one integer with arbitrarily small expected value.
An atomless probability algebra has no nonzero element way below $1$.
One can split any positive event into infinitely many nonzero pieces
and cover by the outside and successive finite unions. Thus the
converse to the locally compact sufficient condition needs care.

## The largest region on which restriction works

Let $X$ be regular and fitted with a finite law. Write $J:X\to B$
for its measured presentation, $\Box$ for the interior with image $JX$
and $D^c$ for the Boolean complement. Put

$$
L_D=\Box(D\vee\Box D^c).
$$

**Checked local test.** There is one sequence of increasing covers
of $D$ such that *every* common report for it lies below $L_D$.
If promotion holds at $1$, then $L_D$ is exactly the greatest
ambient region that can be covered for every such sequence. In the
last statement the cover must justify its answers only where it
meets $D$. The part of $D$ reached is $D\wedge L_D$.

Here is the construction in
[`shrinking_test` and `increasingOn_iff`](../LocaleLean/Integration/RelativePromotion.lean).
Write $D^c=\bigvee_k (JR_k)^c$ by the measured closed normal form.
Exhaust each $R_k$ by finite joins of opens rather below it.
If $JV\wedge D$ lies in one such stage, a separator for that stage
covers $JV\wedge (JR_k)^c$ by an old open inside $D^c$. Doing this
for every $k$ gives $JV\le D\vee\Box D^c$. Openness gives $JV\le L_D$.
In the other direction, on a neighbourhood $R$ with
$JR\le D\vee JK$ and $D\wedge JK=0$, shrink $R$ and add $K$ and
the separator to each row. This gives covers of $1$. Apply promotion
there and intersect back with the shrunken reports.

Thus, assuming promotion at $1$, the following are equivalent.

1. Ideal promotion holds at $D$.
2. $D\le L_D$, or equivalently $D$ is a difference of two old opens.
3. Adjoining the single positive test $D$ generates an observer
   obtainable by continuous price requests.
4. Adjoining the single positive test $D^c$ generates the least fitted
   solution of some hereditary task.

See `relative_iff`, `relative_iff_prices` and `relative_iff_induced`.
The use of the opposite test in item 4 is essential. For every
event to pass this test is precisely **submaximality**, meaning every
event with empty-interior complement is open. Thus the task nucleus
preserves countable meets of ideals exactly when promotion holds at
the top and the observer is submaximal (`ideal_meets_regular_iff`).

## The carrier of an event

A relative observer has a literal σ-frame presentation. Identify
$U,V\in X$ iff $bU\wedge D=bV\wedge D$. This congruence defines the
σ-sublocale $C_D$. A family covers its top exactly when its union
covers $D$. Increasing sequences in the quotient can be lifted by
taking finite unions of representatives. Thus

$$
\text{ideal promotion at }D
\quad\Longleftrightarrow\quad
\text{increasing promotion on }C_D .
$$

For a regular countably based $X$ this is local compactness of $C_D$.
In particular for a faithful finite law on a regular fitted countably
based locally compact $X$, the carrier of $D$ is locally compact iff
$D$ is locally closed. This is a measured analogue of the locally
compact subspace theorem. See [`carrier.promotion_iff`,
`carrier.locallyCompact_iff` and `carrier.subspace_iff`](../LocaleLean/Integration/EventCarrier.lean).
The [carrier calculus](PRIORITY_OBSTRUCTIONS.md) explains what this
construction remembers beyond probability.

## A compact example on paper

Take the one-point compactification of countably many disjoint
convergent sequences, with root $p$ at infinity, limit points $x_k$
and isolated terms $y_{k,n}$. Give every point positive mass with
finite sum. Opens are fitted, regular and countably based. Put
$D=\{p\}\cup\{y_{k,n}\}$. This is dense and fails to be open, hence
fails to be locally closed.

For row $k$, take the complement of the closed tail consisting of
$x_k$ and all $y_{k,n}$ with $n\ge m$. As $m$ grows these opens cover
$D$. Every neighbourhood of $p$ contains a whole sequence, so on
$D$ it fails some row at every stage. The whole compact space has
promotion and restriction to $D$ loses it. Restriction to any closed
event preserves it. This example illustrates the distinction without
any null points or limit ambiguity.

For the standard way-below and regularity background see Picado and
Pultr, [*Frames and Locales*](FramesAndLocales.pdf), VII.5–6.
The equivalences involving measured presentations and acquisition
are checked here. Their historical novelty is open.
