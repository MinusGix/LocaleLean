# Which prices can one region have?

Fix the observable opens and a σ-valuation $\mu$ on them. Allow infinite
prices, with no cover hypothesis. What can a σ-valuation on **all**
regions say about a particular $A$ if it has to agree with $\mu$ on
opens?

For **every presentation of the random coin lattice**, an extension
always exists and the answer is one of the following. The current
logic can be nonfitted and need not have a countable basis. Use the
original null order $P$, including bottom.

| Condition, taking the first applicable row | Possible prices of $A$ |
|---|---|
| $m(A)=\infty$ or the finite compatibility test fails | $\{\infty\}$ |
| $A\wedge R=0$ | $\{m(A)\}$ |
| $0\ne A\wedge R\in P$ | $\{m(A),\infty\}$ |
| $A\wedge R\notin P$ | $[m(A),\infty]$ |

Here $m$ is the price forced locally by the finite opens, and $R$ is
what remains outside them. In the third row the order can detect an
obstruction to even the smallest **positive finite** increase. There
is still an extension assigning infinity. This is a statement about
one region at a time. Joint choices are subject to further constraints
such as modularity.

The table holds on any lattice admitting a fitted presentation with
a faithful finite law. It also holds under the weaker intrinsic hypotheses
of a faithful finite law and [no rare region carrying probability](CONGRUENCE_LAWS.md#the-exact-obstruction).
Use the rare regions for $P$. In both cases every law extends.
The steps below give more general statements on arbitrary σ-frames
and explain exactly where the reference law is used. All the results
in this note have Lean proofs.

## Inputs to the test

Write $L=\mathcal S(X)$, $O_u$ for an open region and $F_u$ for its
closed complement. A patch is an open $u$ of finite price. Put

$$
 \mu_u(x)=\mu(u\wedge x),\qquad
 R=\bigwedge_{u\ \mathrm{patch}} F_u,\qquad
 m(A)=\sup_{u\ \mathrm{patch}} B_{\mu_u}(A),
$$

where $B$ denotes the [finite Boolean price](BOOLEAN_EXTENSION.md).
First require the [implication test](BOOLEAN_EXTENSION.md#a-test-on-the-original-logic-alone)
for each $\mu_u$. This is automatic in the opening table, by
[transport of finite laws](CONGRUENCE_LAWS.md#which-entire-lattices-admit-extensions).
More generally, if a faithful finite law extends, the local tests are
necessary and sufficient for existence of **any** extension of $\mu$.
In that setting failure means every set of possible prices is empty.

Finite compatibility of $A$ means

$$
 \mu(u)<\infty,\qquad O_x\le A\vee O_u
 \quad\Longrightarrow\quad \mu(x)<\infty .
 \tag{1}
$$

One has to allow the extra finite open $u$. An infinite-price open can
be covered by $A$ together with an inexpensive part outside $A$.

## Gluing without a cover

For now take any σ-frame. Let $\mathcal C$ be the lower family generated
by the finite opens under countable joins. Membership means containment
in $O_{\bigvee_n u_n}$ for some increasing sequence of patches. Then

$$
 A\in\mathcal C\quad\Longleftrightarrow\quad A\wedge R=0.
$$

Indeed, a meet equal to zero has a countable submeet equal to zero by
the dual Lindelöf property of $L$. Apply this to $A$ and the $F_u$.
This argument never complements an arbitrary join. In particular,
$R=0$ precisely when $\mu$ is σ-finite on the opens.

The unrestricted extension problem is equivalent to choosing region
extensions $\rho_u$ of all the $\mu_u$ satisfying

$$
 \rho_v(A\wedge O_u)=\rho_u(A)\quad(u\le v).
$$

Any extension gives such a system by cutting with $O_u$. Conversely
take $m_\rho(A)=\sup_u\rho_u(A)$, a directed supremum of σ-valuations.
It restricts back to the chosen system. Every matching extension is at
least $m_\rho$ and agrees with it on $\mathcal C$, by the relative open
join law. Keeping $m_\rho$ on $\mathcal C$ and assigning infinity
elsewhere gives the greatest matching extension. An open outside
$\mathcal C$ already costs infinity. In general $m_\rho$ alone can
underprice such an open.

The construction uses a useful elementary fact. A σ-valuation can be
kept on any lower family closed under countable joins and replaced by
infinity outside. Modularity holds because a join lies in the family
iff both terms do. The construction also preserves continuity on
filtered meets **with a finite-price member**, called the filtered
condition below.

See [InfiniteOutside](../LocaleLean/Integration/InfiniteOutside.lean),
[FinitePatches](../LocaleLean/Integration/FinitePatches.lean),
[PatchFamily](../LocaleLean/Integration/PatchFamily.lean) and
[PriceRemainder](../LocaleLean/Integration/PriceRemainder.lean),
`outsideInfinity`, `exists_iff`, `recover`, `covered_eq` and
`covered_iff_disjoint`.

## Existence and uniqueness

On an arbitrary σ-frame the local implication tests characterize
existence with the filtered condition. Each such extension induces on
each patch the unique cocontinuous finite extension, of price $B_{\mu_u}$.
Conversely, these patch extensions agree on overlaps by finite
uniqueness. Their supremum $m$ satisfies the filtered condition by
approximation on a finite-price member. Keeping $m$ on $\mathcal C$
and assigning infinity elsewhere gives an extension satisfying the
condition. It dominates even the unrestricted extensions, since each
finite Boolean price is an upper bound on all finite extensions.

For **any fixed compatible system**, a matching extension can price $A$
finitely iff (1) holds and $m_\rho(A)<\infty$. In that case the minimum
$m_\rho(A)$ is attained. The necessity is immediate from monotonicity
and subadditivity. For sufficiency keep $m_\rho$ on

$$
 J_A=\{B:\exists C\in\mathcal C,\ B\le A\vee C\}
$$

and put infinity outside. To check agreement on an open in $J_A$,
suppose $O_x\le A\vee O_v$ with $O_v$ covered and $m_\rho(O_x)$ finite.
Then $\mu(x\wedge v)=m_\rho(O_{x\wedge v})<\infty$. The inclusion still
holds with $x\wedge v$ replacing $v$, so (1) forces $\mu(x)<\infty$.
Consequently $O_x$ is covered. When $m_\rho(O_x)$ is infinite we already
have equality since $m_\rho(O_x)\le\mu(x)$.

Thus uniqueness with a fixed system means exactly that **every region
passing both tests is covered**. With the Boolean system this is the
test for uniqueness among extensions satisfying the filtered condition.
If $\mu$ increases strictly on comparable finite-price opens, the patch
carriers are $O_u$ and every extension induces the Boolean system.
Both the existence and uniqueness criteria then apply unrestrictedly.

See [LocalExtensions](../LocaleLean/Integration/LocalExtensions.lean),
[PatchFeasibility](../LocaleLean/Integration/PatchFeasibility.lean) and
[PatchUniqueness](../LocaleLean/Integration/PatchUniqueness.lean),
`local_iff_greatest`, `feasible_iff`, `forced_iff`, `unique_iff`,
`StrictOnFinite.unrestricted_iff` and `StrictOnFinite.uniqueness`.

## The contribution of the remainder

A cut by an arbitrary region can fail to distribute over countable joins.
A cut by $R$ **does** distribute. More generally, the cut by $B$ distributes
over countable joins iff the regions disjoint from $B$ are closed under
countable joins. Test a putative inequality with complemented separators
and use distributivity of cuts by these separators. For $B=R$ the
disjoint regions are precisely $\mathcal C$.

If $\rho$ satisfies the filtered condition and $\rho(A)$ is finite then

$$
 \rho(A)=m(A)+\rho(A\wedge R).
 \tag{2}
$$

Apply additivity to the complementary cuts of $A$ by $O_u$ and $F_u$.
The infimum of the second terms is $\rho(A\wedge R)$ by the filtered
condition. Finiteness allows passage to the supremum of the first terms.

For this class of extensions the opening table holds on any σ-frame
if the last row means that **some** region law satisfying the filtered
condition gives $A\wedge R$ a positive finite price, and the third row
means the remainder is nonempty but no such law exists. Necessity follows
from (2). For sufficiency start with the minimum construction on $J_A$.
Add a suitable finite multiple of the witnessing law cut by $R$. This
changes no finite observable price and leaves infinity unchanged on the
other opens. The greatest extension supplies the infinite endpoint.

See [ClosedMeets](../LocaleLean/Integration/ClosedMeets.lean),
[PriceRemainder](../LocaleLean/Integration/PriceRemainder.lean),
[PriceArithmetic](../LocaleLean/Integration/PriceArithmetic.lean) and
[PriceRange](../LocaleLean/Integration/PriceRange.lean),
`remainder_distributes`, `split_finite`, `extend_residue`,
`price_infinite_iff` and `price_finite_iff`.

## Why the null order suffices for the last distinction

A single faithful finite observable law admitting an extension forces
**every extendible finite law** on this logic to have a unique extension,
which is cocontinuous. Add the faithful reference to the extension and
apply the faithful finite theorem. Cancel the finite reference price,
also in the filtered limit. This proves necessity of the local tests
for unrestricted existence and agreement on all patches.

A faithful law also makes all σ-ideals of opens principal. In particular
there is a greatest covered open $v$. Now $R=F_v$, and splitting across
the complementary pair $O_v,F_v$ proves (2) even at infinite prices and
without the filtered condition.

Finally transport the reference from a fitted presentation with a faithful
finite law along the given lattice isomorphism. It is faithful on the
current opens. Its zeros are the [intrinsically rare regions](ALL_LOGICS.md).
If such a region $B$ receives finite price from **any** law $\nu$ on
regions, use the original fitted logic and consider the finite law
$x\mapsto\nu(B\wedge O_x)$. Its ordinary outer price at $B$ is $\nu(B)$.
Absolute continuity with respect to the faithful reference makes that
price zero. Conversely the reference itself charges every nonrare
region positively and finitely.

This proves the table. In particular every price achievable at a single
region can also be achieved there under the filtered condition. This
does not establish that every extension satisfies the condition.

See [PrincipalRemainder](../LocaleLean/Integration/PrincipalRemainder.lean)
and [PriceReference](../LocaleLean/Integration/PriceReference.lean),
`determined_by_reference`, `decomposition`, `zero_of_finite_charge`,
`PriceReference.transport`, `extends_iff`, `unique_iff`, `every_price`,
`finite_range` and `infinite_range`.
