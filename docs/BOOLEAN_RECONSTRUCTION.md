# A binary relation on zero regions recovers the observable logic

On the random fair-coin locale keep one vertex for every **Boolean
sublocale**. This means that every observation has a complement after
restriction to the sublocale. All these vertices are null. No vertex
carries a probability, and no vertex contains a nonempty exactly
isolable exception.

Retain just the symmetric relation
$$
                a\,R\,b \quad\Longleftrightarrow\quad
                    a\vee b\text{ is Boolean}.
$$
It includes every loop. **This determines the original σ-frame of
observations and all its isomorphisms.** There is no need to supply the
inclusion order, a list of opens, prices, the ambient region lattice or
even a distinguished vertex. The relation decides if two vertices
can be parts of a single Boolean sublocale.

The choice of vertices matters. The [entire null order](NULL_RECONSTRUCTION.md)
recovers all regions, but a symmetry preserving every price can move the
observed family. The Boolean sublocales are a specific subfamily. Marking
them in the null order recovers the actual family of opens there as well.

## Reconstruction in three steps

1. Put $N(a)=\{b:a\,R\,b\}$ and order the vertices by **reverse**
   inclusion of these neighborhoods,
   $a\le b\ \Leftrightarrow\ N(b)\subseteq N(a)$.
2. For a vertex $b$, form
   $$
      H_b=\{a:\ \forall x\le a,\ x\,R\,b\ \Longrightarrow\ x\le b\}.
   $$
   In an input already equipped with inclusion, use the existence of a
   common upper bound for $x,b$ as the definition of $x\,R\,b$.
3. Order the family of the $H_b$ by **reverse** inclusion. This is the
   σ-frame. Its binary meets and countable joins are determined by that
   order.

Let $X$ be the observable σ-frame, $L=\mathcal S(X)$ its σ-sublocale
lattice, $O_u$ the open associated with $u$ and $C_u$ its closed
complement. Write $D_u$ for the smallest dense sublocale of $C_u$.
The dictionary proved below is
$$
     u\longmapsto H_{D_u},\qquad
     H_{D_u}=\{a\text{ Boolean}:a\le C_u\}.
$$
It is the second comparison, on the $H_b$, which uses containment of
closed hulls. Simply reversing the first comparison would be wrong.
For instance on the coin, take a nonempty closed part with empty
interior. Its smallest dense part and $D_\bot$ are disjoint and
nonempty, although one closed hull is contained in the other.

## How general is it?

| Data supplied | Sufficient hypotheses | Recovered |
|---|---|---|
| All clear congruences in sublocale order, principal ones marked | Fitted σ-frame | $X$ |
| Boolean sublocales in inclusion order | Fitted, all σ-ideals of opens principal | $X$ |
| Boolean sublocales with $R$ alone | Previous row and no nonempty closed Boolean sublocale | $X$ |
| Boolean null sublocales in inclusion order for any law $\mu$ | Fitted, admits some faithful σ-valuation | Logic on $\bigvee\{Z:\mu^*Z=0\}$ |

One faithful finite law and generation of top by its nulls suffice for
the third row. Every Boolean part is then null. In the last row the
selecting valuation may differ from $\mu$. The statement applies even
when $\mu(\top)=\infty$.

The hypotheses in the third row cannot just be dropped. On a Boolean
base every restriction is Boolean. The relation is complete, so all
neighborhoods coincide and step 1 cannot distinguish any two vertices.
The inclusion version of the theorem still applies when σ-ideals are
principal. See also [the Boolean measure algebra](DETECTION_THRESHOLD.md).

## Why the closed-hull test works

Here is the proof even for a fitted σ-frame with nonprincipal σ-ideals.
Use the clear congruences $D_I$ indexed by σ-ideals $I$, ordered by
sublocale inclusion. The formula is
$$
  a\equiv_{D_I} b\quad\Longleftrightarrow\quad
  \forall t,\quad a\wedge t\in I\ \Longleftrightarrow\ b\wedge t\in I .
$$
In particular $D_I\le C_u$ iff $u\in I$. Write $D_u=D_{\downarrow u}$.
In step 2, $a,x$ and common upper bounds range over **all** clears.
Use only principal $b$ in step 3.

Two elementary facts explain the test.

* **Separated hulls give a common upper bound.** If $u\in I$, $v\in J$
  and $u\vee v=\top$, both clears lie below $D_{I\cap J}$. Indeed
  $z\in I$ iff $z\wedge v\in I\cap J$. Apply the clear formula with
  the test $t\wedge v$. Use $t\wedge u$ for the other inclusion.
* **A principal clear is closed inside any clear containing it.**
  If $D_v\le D_I$ then $C_v\wedge D_I=D_v$. For the nontrivial
  inclusion, $I\subseteq\downarrow v$. In the test for $D_I$,
  $(z\vee v)\wedge t\in I$ iff $v\wedge t\in I$ and
  $z\wedge t\le v$. Thus equivalence on $D_v$ suffices for equivalence
  on the indicated intersection.

If $a\le C_v$ and $x\le a$ has a common upper bound $D_I$ with
$D_v$, the second fact gives $x\le D_v$. Conversely, suppose
$a\in H_{D_v}$. For every open $O_u$ containing $C_v$ we have
$u\vee v=\top$. Every clear below $a\wedge C_u$ has a common
upper bound with $D_v$ by the first fact. It therefore lies below
$D_v$, and is empty because $D_v\le O_u$. Clears generate all
regions by joins. Hence $a\wedge C_u=0$. Fittedness now gives
$a\le C_v$. In particular
$$
                 D_u\in H_{D_v}\quad\Longleftrightarrow\quad v\le u.
$$

With principal σ-ideals the clears coincide with the Boolean sublocales.
Booleanity is hereditary, so having a common Boolean upper bound is
equivalent to the join being Boolean.

## Why compatibility detects inclusion

Suppose $N(b)\subseteq N(a)$, with $b=D_v$. We have $a\,R\,b$ since
$b\,R\,b$. It suffices to show $a\le C_v$, by step 2 applied to $a$
itself. Fix $u$ with $u\vee v=\top$. The Boolean region $a\wedge C_u$
is some $D_t$. Its hull $C_t$ lies in $C_u$.

Every Boolean $x\le C_t$ is compatible with $b$ by separation. It is
therefore compatible with $a$ and hence with $D_t$. The closed-hull
test gives $x\le D_t$. By generation, **$C_t=D_t$**. This is a closed
Boolean part, so it is empty under the third row's hypothesis.
Consequently $a\le O_u$. Fittedness gives $a\le C_v$ as required.
The converse follows from heredity.

## Placement, symmetries and the law

When the vertices are marked inside $P$, embed each as a principal
bounded-join ideal. In the completion, $\bigvee H_b$ is precisely its
closed hull, by clear generation. Taking the complements of these joins
gives exactly the original open family. In particular a null-order
symmetry is induced by an isomorphism of the observable logic iff it
preserves the Boolean marking in both directions. This also explains
why a mark at [the smallest dense sublocale alone](DENSE_RECONSTRUCTION.md)
is insufficient.

Even without the ambient order, all the constructions commute with
isomorphisms. For marked clears, the induced map on principal entries
determines every other entry because $D_I\in H_{D_u}$ iff $u\in I$.
Clear generation then gives uniqueness on the entire region lattice.
Conversely any logic isomorphism transports clear congruences and
preserves the principal marking.

On coins, every faithful probability is obtained from the fair law
by an automorphism of this relation, by [the measured classification](COIN_LOGIC.md).
Thus knowing the abstract logic and its action on these null pieces
still leaves numerical freedom. A [specified motion](SHIFT_RECONSTRUCTION.md)
can remove it.

## Why the mixed case gives a quotient

Put $J=\bigvee P$. With an auxiliary faithful valuation every Boolean
piece admits countable subcovers. For Boolean $a\le J$, take a countable
subcover from $P$. Its join is null, so $a$ is null. Thus the Boolean
nulls are exactly the Boolean parts below $J$. Restriction to $J$
identifies these with the Boolean sublocales of $J$ itself. Fittedness
and principality pass to the quotient. The second row recovers that
quotient logic. The profile of the image of $u$ consists of exactly
the Boolean nulls below $C_u$.

## Verification and context

All reconstruction and isomorphism statements above are checked in Lean.

* [ClearOrder](../LocaleLean/SigmaSublocale/ClearOrder.lean) and
  [ClearIsomorphisms](../LocaleLean/SigmaSublocale/ClearIsomorphisms.lean)
  prove `closure`, `compare`, `isoEquiv` and `sublocales_unique`.
* [BooleanOrder](../LocaleLean/SigmaSublocale/BooleanOrder.lean),
  [BooleanCompatibility](../LocaleLean/SigmaSublocale/BooleanCompatibility.lean)
  and [CompatibilityLogic](../LocaleLean/SigmaSublocale/CompatibilityLogic.lean)
  give `logic`, `inclusion`, `fromRelation` and `relationIsoEquiv`.
* [BooleanExceptions](../LocaleLean/Integration/BooleanExceptions.lean),
  [BooleanNullOrder](../LocaleLean/Integration/BooleanNullOrder.lean)
  and [BooleanMarking](../LocaleLean/Integration/BooleanMarking.lean)
  give `fromBoolean`, `booleanSymmetries_orbit`, `logicOnNullJoin`,
  `marked_opens` and `marked_iff`.

[Manuell, *A special class of congruences on κ-frames*](1705.07085v1.pdf)
gives the clear formula, the order warning in Example 3.6, generation
in Theorem 3.7, the d-reduced quotient characterization in Lemma 3.9
and the behavior of principal closed restrictions in Lemma 3.15.
The directions of inclusion above are in sublocale order. The questions
here concern recovering the observable order from those entries and
recovering their order from compatibility. No priority claim is intended.
