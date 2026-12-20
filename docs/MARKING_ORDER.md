# Changing the ambient Boolean decisions

Fix a coframe $M$ realized as $[T,1]$ in the random coin region
lattice $L$, with $T$ null. Its [markings](UPPER_MARKINGS.md)
are the possible images of $C(L)$ in $C(M)$, ordered by inclusion.
If desired, fix any admissible price on $M$ throughout. The same
markings remain possible.

**Every marking can be made strictly smaller. Any finite set of
extra decisions can be adjoined. A countably generated enlargement
is a marking exactly when finitely many of the generators suffice.**
Here generation is ordinary Boolean generation. A countable sequence
may well lie in a much larger marking.

Let $\mathfrak c=2^{\aleph_0}$. There are exactly $\mathfrak c$
markings. Below each one, and strictly between any two comparable
distinct ones, there are $\mathfrak c$ pairwise incomparable markings.
A maximal one exists iff $C(M)\simeq C(L)$, and then it is the
whole of $C(M)$. There are
[$2^{\mathfrak c}$ examples with no maximal marking](MANY_UPPER_INTERVALS.md).

## Adjoining one decision

Represent $D$ by $q:L\to M$ with base $T$. A new $c\in C(M)$ has
a regular lift $R$ with $q(R)=c$ and nonzero boundary
$B=R\wedge\neg R\le T$, where $\neg$ denotes co-Heyting supplement.
Use the [separation construction](BOUNDARY_TWINS.md) to put the two
regular sides $R,\neg R$ on complementary parts of a new coin copy.
This replaces $T$ by a null base with the same upper interval and
exactly the same prices. The two copies can make their complemented
decisions independently.

In detail, every complemented decision in a lower interval $[0,Y]$
is the cut of an ambient complemented decision. Use complemented
interpolation between two disjoint regions. Countable witnesses at
zero reduce separation to countably many constraints. Disjointify
them into a genuine partition and take the subpartition of the
chosen sign. Apply this lifting on each side. Thus the enlarged
marking consists exactly of

$$
         (u\wedge c)\vee(v\wedge c^c),\qquad u,v\in D.
$$

The construction preserves in both directions the condition that
the base has no nonzero exact part. Iterate for finite sets. It
follows also that if $T$ contains a nonzero exact part, $C(M)$
cannot be finitely generated over $D$. A full marking has base
in $\mathcal N_2$, hence no such part, a property detected by
[reflection of partition sums](UPPER_MARKINGS.md).

## Why directed countable unions behave differently

For markings $D\subseteq E$, let $(H_n)$ be a countable family
of markings above $D$ directed by inclusion. Then

$$
          E\subseteq\bigcup_n H_n
          \quad\Longrightarrow\quad
          \exists n,\ E\subseteq H_n .
$$

Taking $H_n$ to be the successive finite stages gives the countable
generation assertion, even for a marking **contained** in the
generated algebra and containing $D$.

Here is the diagonal argument.

1. On any genuine countable partition of top in the source $C(L)$
   one can paste arbitrary decisions. Meet the complements of the
   rejected alternatives on each part. The two opposite choices
   give complements because the parts cover in the sense of
   [partition sums](COMPLEMENTED_RECONSTRUCTION.md). This pasting
   works in every marking containing $D$ along the image of the
   partition. The inclusion of markings gives a coframe lift,
   hence the partition remains genuine in the larger presentation.
2. Call a source cut good if all decisions in $E$ restricted to
   its image land in one common $H_n$. Directedness makes a cut
   good if both sides of a binary split are good. If top is bad,
   follow bad sides along the countable observation tests. These
   tests leave no nonzero region with determinate answers to all
   of them. Indeed agreement on a generating basis forces all
   opens to have determinate answers, precluded by atomlessness
   and fittedness on the coin.
3. The exits from the descending path partition top. In every tail
   and for each $n$, some exit has a restriction of a member of $E$
   outside $H_n$. Otherwise pasting in $H_n$ would make the
   corresponding tail good. Choose successively later exits for
   successive $n$ and paste their witnesses in $E$. The resulting
   decision escapes every $H_n$, a contradiction.

The proof only needs the $H_n$ to contain zero and be closed under
restriction by $D$, finite joins and assembly along these partitions.
For an arbitrary family $(a_i)$ in $C(M)$ it implies

$$
 \begin{aligned}
  &\forall x\in E,\quad \{i:x\wedge a_i\notin D\}\text{ is finite}\\
  &\hspace{10mm}\Longrightarrow
   \{i:\exists x\in E,\ x\wedge a_i\notin D\}\text{ is finite}.
 \end{aligned}
$$

If the conclusion fails take a sequence of distinct exceptional
indices. Use for $H_n$ the decisions whose restrictions along the
tail from $n$ onward belong to $D$.

## How much room lies between two markings?

For $D\subsetneq E$ take $c\in E\setminus D$ and its lift $R$ as
above. For $a\in C(L)$ the exact variation formula is

$$
              c\wedge q(a)\in D \iff B\wedge a=0 .
$$

Indeed the regular lift on that cut is $R\wedge a$. It is
complemented exactly when its two regular signs have no overlap.
The [branching theorem](RARE_BRANCHING.md) supplies ambient cuts
whose intersections with $B$ are nonzero and pairwise disjoint,
indexed by the reals. Denote the images of the cuts by $a_i$.
Then $c\wedge a_i$ is new but $c\wedge a_i\wedge a_j$ is old for
distinct indices. The $a_i$ themselves need not be disjoint.

For each set $S$ of indices form

$$
              G_S=D[c\wedge a_i:i\in S] .
$$

Restriction to $a_j$ shows $c\wedge a_j\in G_S$ iff $j\in S$.
This embeds the powerset of the reals into the interval of
**Boolean subalgebras** between $D$ and $E$. The members which
are markings are precisely those with finite $S$. In fact each
element of $G_S$ uses finitely many generators. Uniform finiteness
as proved above implies that every marking between $D$ and $G_S$
is contained in a common finite stage. To remove the remaining
generators, restrict the Boolean expression to the union of its
exceptional cuts and to the complement of that union. On all other
generator cuts it is old and off the finitely many cuts in the
expression there is no new decision.

The singletons give the claimed antichain. A marking has a code by
a coframe map from $L$ to $M$, determined by countably many
complemented values, each with a real code. This gives the matching
upper bound.

## Downwards and upwards

Take a nonzero exact null $G$. By the
[measured interval theorem](INTERVALS.md), $[G,1]$ is a copy of
$L$ with the same prices. Precompose any presentation by this
quotient. The new base contains $G$. The marking strictly shrinks
since the quotient at $G$ misses some complemented decisions and
the original presentation is injective on complemented elements.
Applying the antichain result between the two gives the lower
bound even at a fixed price.

In the other direction adjoining one decision shows that only the
full Boolean order can be maximal. The
[recognition theorem](UPPER_MARKINGS.md) decides when it occurs.
If it fails there are continuum many incomparable enlargements
above each marking.

## Lean sources

* [ComplementedInterpolation](../LocaleLean/Integration/ComplementedInterpolation.lean),
  [SplitDecisions](../LocaleLean/Integration/SplitDecisions.lean),
  [SeparateExact](../LocaleLean/Integration/SeparateExact.lean),
  [GeneratedDecisions](../LocaleLean/Integration/GeneratedDecisions.lean)
  and [FiniteMarkings](../LocaleLean/Integration/FiniteMarkings.lean).
* [PastingDecisions](../LocaleLean/Integration/PastingDecisions.lean),
  [MarkingPasting](../LocaleLean/Integration/MarkingPasting.lean),
  [VanishingTests](../LocaleLean/Integration/VanishingTests.lean),
  [EscapingPartitions](../LocaleLean/Integration/EscapingPartitions.lean),
  [MarkingCompactness](../LocaleLean/Integration/MarkingCompactness.lean),
  [CountableMarkings](../LocaleLean/Integration/CountableMarkings.lean)
  and [UniformExceptions](../LocaleLean/Integration/UniformExceptions.lean).
* [DecisionVariation](../LocaleLean/Integration/DecisionVariation.lean),
  [BetweenMarkings](../LocaleLean/Integration/BetweenMarkings.lean),
  [SeparatedDecisions](../LocaleLean/Integration/SeparatedDecisions.lean)
  and [FiniteSupports](../LocaleLean/Integration/FiniteSupports.lean).
* [StackMarkings](../LocaleLean/Integration/StackMarkings.lean),
  [SmallerMarkings](../LocaleLean/Integration/SmallerMarkings.lean),
  [MarkingSize](../LocaleLean/Integration/MarkingSize.lean)
  and [MaximalMarkings](../LocaleLean/Integration/MaximalMarkings.lean).
