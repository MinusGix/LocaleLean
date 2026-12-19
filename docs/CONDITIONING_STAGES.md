# Conditioning in stages

Imagine first learning a coarse report, then a finer one, and eventually
the outcome. Which questions about the outcome can be answered by
averaging the intermediate prices? It matters where those prices are
available. An intermediate price may be continuous only **after** a
refinement of the intermediate reporting space.

Here are the new results in this library. All maps act on tests, so
the arrows go from coarser reports towards finer ones.

* Conditional expectation of signed classes exists along any
  measure-preserving map out of a finite fitted base. It is a positive
  linear contraction with an isometric right inverse.
* Every such map has a simultaneous continuous conditional law on
  the measured Boolean hull of the reporting space. It needs no
  filtration, choice of outcomes or faithfulness assumption on either
  original valuation.
* Two successive conditional laws integrate to the direct one. The
  first stage must price tests on the space where the second law is
  displayed. The tower identity holds for every nonnegative lower
  function, including those with infinite integral.
* For a map between fitted spaces, determination of dominated laws,
  recovery of all signed classes and preservation of the Boolean event
  algebra are equivalent. This identifies the exact scope of the
  [observer lattice](OBSERVER_LATTICE.md).
* After any determining acquisition, the whole order of further
  observers is the interval above the new one. Successive price
  families combine into one request with the same readouts.

These are Lean results. The classical tower property and the
Radon–Nikodým approach to conditional expectation are standard.
The particular content here is their formulation on σ-frames, the
domains of the continuous readouts and the comparison of observers.
No historical priority claim is intended.

## The signed map

Let $b:X\to Y$ preserve laws, $\nu(bU)=\mu(U)$. Assume $X$ fitted
and $\mu$ finite. Finiteness of $\nu$ follows by taking $U=1$.
For $x\in L^1(\nu)$ there is a unique $\mathsf E_b x\in L^1(\mu)$ with

$$
\int_U\mathsf E_b x\,d\mu=\int_{bU}x\,d\nu
\qquad(U\in X).
$$

Write the prize as a difference of integrable lower functions. Weight
$\nu$ separately by each account and restrict the two laws along $b$.
A $\mu$-full report pulls back to a $\nu$-full open, which has no
effect on either weighted integral. Hence both new laws preserve the
full opens, so the [Radon–Nikodým theorem](../LocaleLean/Integration/RadonNikodym.lean)
applies. Subtract and use signed extensionality on old opens.

The key norm formula, formerly available under a clopen-generation
hypothesis, now holds on every finite fitted base.

$$
\|s\|_1=\sup_{U\in X}\left(2\int_U s\,d\mu-\int s\,d\mu\right).
$$

For the upper bound, approximate both laws by finite bets uniformly
on complemented sublocales and in the norm of the corresponding
classes. A sign test for their difference selects a complemented
sublocale. Enlarge that sublocale to an open at arbitrarily little
cost to the negative law, using its outer mass. The positive law only
gains. The reverse inequality holds for each test by the definition of
variation.

The formula immediately gives $\|\mathsf E_b x\|\leq\|x\|$. Pulling
back prizes $b^*$ preserves each representative's cost. Equality of
representatives survives pullback by testing their cross sums at
rational cuts, using equality in measure after intersection with an
arbitrary new test. Thus $b^*$ is a contraction too. Since
$\mathsf E_b b^*=\mathrm{id}$, pullback is isometric.

A class is positive iff its integral is monotone on reports, iff its
norm equals its total integral. For the converse, pull the class to its
continuous version on the faithful hull. Equality of norm and integral
forces the negative part to vanish. The remaining nonnegative layer
valuation gives monotonicity on the original reports.

For $X\xrightarrow{b}Y\xrightarrow{c}Z$ with $Y$ also fitted,
integration on $U$ gives the signed tower equation
$\mathsf E_b\mathsf E_c=\mathsf E_{cb}$. The signed calculation does
not require a continuous intermediate display.

## Integration of the actual displays

Write $J_X:X\to H_X$ for the Boolean hull and $m_X$ for its mass.
For $E\in Y$ define

$$
K_b(E)=\operatorname{price}_X(\mathsf E_b\mathbf1_E).
$$

This is a continuous real function on $H_X$. It is between zero and
one, modular in $E$ and calibrated by

$$
\int_{J_X U}K_b(E)\,dm_X=\nu(E\wedge bU).
$$

For $E_n$ increasing, the strict upper test at any rational $q$ for
$K_b(\bigvee_n E_n)$ is the join of the tests for $K_b(E_n)$. This
is the lower-function version of continuity from below. The old
`Experiment` API with finite generating reports remains available.
`Experiment.expect_density` identifies its densities with these
conditional classes.

The integration operation uses **only** the displayed kernel. For any
nonnegative lower function $f$ take rational levels
$0=q_0\leq q_1\leq\cdots\leq q_n$ and form the lower function

$$
\sum_{i=1}^n (q_i-q_{i-1})K_b(\{f>q_i\}).
$$

The supremum over lists is written $K_b[f]$. Refinement of lists
increases the sums, and a countable cofinal sequence suffices.
The [pointfree Tonelli construction](../LocaleLean/Integration/Tonelli.lean)
permits integration of these sums under a further valuation. Applying
it on each old report gives

$$
\int_{J_X U} K_b[f]\,dm_X=\int_{bU} f\,d\nu.
$$

### The crucial domain in the tower

Let $j:Y\to B$ be a measured space of intermediate displays. For the
canonical intermediate law take $j=J_Y$. The first kernel must be
that of $jb:X\to B$ so it can price the threshold events in $B$.
The desired equation is then well typed.

$$
\boxed{\qquad K_{J_Y b}\big[K_c[f]\big]=K_{cb}[f].\qquad}
$$

In particular, taking an indicator gives the direct continuous
probability by integrating the intermediate conditional probability.
The equation in Lean is an equality of lower functions. For events
the direct side is the lower function of a continuous real, so the
iterated side has exactly that continuous display.

The proof of `ReportKernel.tower` allows a general intermediate
kernel on $B$ calibrated on $Y$, and general outer and direct kernels
on a common faithful finite display space $A$ calibrated on $X$.
Only the **final** map $X\to A$ has to determine signed classes.
Successive calibrations give the same integral on each old report.
For integrable $f$ the two lower functions have finite integrals.
Signed determination and faithfulness give their equality. For
arbitrary $f$, pass to increasing finite staircases. The theorem
assumes the experiment has finite mass. It places no bound on $f$.

Neither a conditional measure on every ordinary fibre nor a choice
of a sample point is involved. Equality of one iterated price also
does not decide whether two paths expose the same intermediate tests.

## When is the event algebra unchanged?

For a measured $b:X\to Y$ between fitted bases with finite laws the
following conditions are equivalent. Both original laws may identify
distinct opens.

1. Two σ-valuations dominated by $\nu$ on all opens and agreeing on
   $bX$ are equal. This is `Determining`.
2. The extension $\widehat b:H_X\to H_Y$ is a measured isomorphism.
3. Old integrals determine every signed class on $Y$.
4. $b^*$ is onto $L^1(\nu)$. Equivalently $\mathsf E_b$ is injective.
5. There exists a measured $i:Y\to H_X$ with $ib=J_X$. It is unique.

If $\nu$ is faithful, these are also equivalent to the small-overlap
condition of [conditioning iteration](CONDITIONING_ITERATION.md).
For every $V\in Y$ and every $\epsilon>0$ there is $U\in X$ with
$V\vee bU=1$ and $\nu(V\wedge bU)<\epsilon$.

**Why bounded tests suffice.** For each event $E$ of $H_Y$, form
$K_{J_Y b}(E)$ on $H_X$. Pull it back along $\widehat b$. The result
and $\mathbf1_E$ are bounded by one and agree in integral on all
$J_Y bU$. Since $J_Y$ is determining, (1) gives equality of these
lower functions. Their strict upper cuts at zero exhibit a preimage
of $E$. Injectivity of $\widehat b$ follows from preservation of the
faithful hull mass. This proves (2).

On any hull, old integrals suffice for arbitrary signed classes.
Indeed two finite laws agreeing on the marked opens agree on their
complements by modularity and then on finite unions of complements.
The countable closed normal form and continuity from below conclude.
Apply this to the positive and negative accounts of a class with
zero old integrals. This also proves that **every integrable continuous
real function on the hull is the price of a unique old class**.

Transport through $\widehat b$ now gives (3). Conversely every
dominated law preserves null sublocales by monotonicity of outer
mass, hence has a signed density, so (3) implies (1). The signed
left-inverse identity gives (4). Under (2), $i=\widehat b^{-1}J_Y$
supplies (5). Under (5), pull signed classes further along $i$ and
use determination on $H_X$. This recovers (3).

With a faithful target the factor $i$ embeds the reports of $Y$.
The hull's outside covers restrict to $Y$ because $i$ reflects
equalities. The converse follows by testing dominated valuations on
the overlap. Thus the order in the observer lattice is the order of
these intermediate spaces up to measured isomorphism over $X$.

## Acquiring further information

The determination hypothesis has a second use. After learning
the reports of $Y$, can one continue as if one had started there?
For a determining map $b:X\to Y$ the answer is yes, for the whole
order of further fitted observers on the same event algebra.

Let $i:Y\to H_X$ be the unique placement above and put $S=iY$.
The extension $\widehat b$ has inverse $p:H_Y\to H_X$ satisfying
$pJ_Y=i$. Transporting report families along $p$ gives an order
isomorphism

$
  \operatorname{Obs}(Y,\nu)\ \cong\
  \{T\in\operatorname{Obs}(X,\mu)\mid S\subseteq T\}.
$

The forward map sends $R$ to $pR$. Its inverse transports
along $\widehat b$. The two maps preserve separation witnesses
and old tests, so no presentation choices enter the order.
This statement allows nonfaithful starting laws. Isomorphism of
the actual presenting σ-frames from agreement of their images
uses faithful presentations.

For a new signed class $y$ on $Y$, the price pulled back along $p$
is exactly the price of $\mathsf E_b y$ on $H_X$. Determination
makes this change of classes invertible. Consequently requesting
a family $t$ at the new stage gives the reports generated by $S$
and the old-base prices of the classes $\mathsf E_b(t_j)$.

In particular start by requesting a family $s$ on $X$ and then
any family $t$ on its price space. If $b_s$ denotes the first
acquisition map, the single family

$
   (s_i)_{i\in I}\quad\text{together with}\quad
   (\mathsf E_{b_s}t_j)_{j\in K}
$

generates a measured space isomorphic over $X$ to the two-stage
space. The isomorphism matches every readout from both stages.
This includes infinite families and requests made on the new
space. With an arbitrary observation map that adds event classes,
conditional expectation still obeys its tower identity, but it
is no longer the inverse of pullback.

## Verified declarations

Names in the table are in `LocaleLean.Integration.Conditioning` unless indicated.

| File | Declarations |
|---|---|
| [FittedTests](../LocaleLean/Integration/FittedTests.lean) | `Integration.signed_density`, `SignedLayer.norm_eq_iSup_fitted` |
| [ConditionalClass](../LocaleLean/Integration/ConditionalClass.lean) | `calibrated_class`, `expect_on`, `norm_expect_le`, `expect_pull`, `norm_pullClass`, `expect_comp` |
| [PriceRepresentation](../LocaleLean/Integration/PriceRepresentation.lean) | `hull_valuation_ext`, `hull_classes`, `classEquiv`, `exists_price_iff` |
| [PriceOrder](../LocaleLean/Integration/PriceOrder.lean) | `price_nonneg_iff`, `positive_iff_norm` |
| [ReportKernel](../LocaleLean/Integration/ReportKernel.lean) | `ReportKernel.integrate`, `ReportKernel.Calibrated.on_report` |
| [ConditionalKernel](../LocaleLean/Integration/ConditionalKernel.lean) | `Kernel.law`, `Kernel.calibrated`, `Kernel.increasing_cut` |
| [ConditionalTower](../LocaleLean/Integration/ConditionalTower.lean) | `ReportKernel.tower`, `Kernel.tower`, `Kernel.tower_event` |
| [DeterminingMaps](../LocaleLean/Integration/DeterminingMaps.lean) | `recover_event`, `determining_iff_extend`, `determining_iff_classes`, `determining_iff_pull` |
| [HullFactor](../LocaleLean/Integration/HullFactor.lean) | `Determining.hom_ext`, `determining_iff_factor`, `determining_iff_covers` |
| [ObserverMaps](../LocaleLean/Integration/ObserverMaps.lean) | `HullPlacement.exists_iff`, `realizes`, `factors_iff`, `iso_of_eq` |
| [Acquisition](../LocaleLean/Integration/Acquisition.lean) | `HullPlacement.interval`, `completed_price`, `price_stage`, `successive_reports`, `successive_iso` |
