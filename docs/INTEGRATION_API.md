# Choosing an integration entry point

Use the narrowest interface matching the integrand and its hypotheses. The table
below gives the preferred public entry points. The comparison lemmas preserve
access to existing definitions.

| Input and setting | Preferred entry point | Result and obligations |
|---|---|---|
| Nonnegative extended lower-real function, any σ-frame and valuation | `layerIntegral μ f`, with `f : LowerFunction X` | `ℝ≥0∞`. Handles open indicators and increasing limits. Use `f.toLower` to convert a `NonnegFunction` first. |
| Analytically nonnegative pointfree real function, any σ-frame and valuation | `nonnegIntegral μ f`, with `f : NonnegFunction X` | `ℝ≥0∞`; nonnegativity is carried by the input. No finiteness assumption. This is the lower integral over nonnegative rational simple minorants. |
| Nonnegative rational simple function, explicit finite calculation | `simpleIntegral μ f hf` | `ℝ≥0∞`; `hf : IsNonnegSimple f`. Agreement with the bundled entry point is `nonnegIntegral_ofSimple`. |
| Absolutely integrable pointfree real function | `signedLayerIntegral μ F h` | `ℝ`. Requires `h : LayerIntegrable μ F`. The inner integral on a product is a signed class. |
| Signed rational simple function | `signedSimpleIntegral μ f hf` | `ℝ`; `hf : SimpleIntegrable μ f` guarantees finite absolute integral. On a finite valuation, `IsSimple.integrable` supplies this proof. |
| Continuous pointfree Cantor payoff under fair coins | `CantorSpace.continuousExpectation F` | `ℝ`; compactness supplies integrability. Real linearity, monotonicity and the stated spatial convergence laws are proved. |
| Continuous pointfree Cantor payoff under another finite Borel measure | `CantorSpace.spatialIntegral ν F` | `ℝ`; requires `IsFiniteMeasure ν`. This agrees with signed simple integration and uses the proved classical comparison. |

For order and valuation questions start with the
[reconstruction guide](RECONSTRUCTION_GUIDE.md).
[Null orders](NULL_RECONSTRUCTION.md), [exact tests](EXACT_RECONSTRUCTION.md)
and [coframe maps](NULL_MAPS.md) have separate interfaces.
For the kernel of a change of observations see
[survival](SURVIVAL.md). For measured maps between regular pointless
logics with faithful probabilities see [copy actions](COPY_ACTIONS.md).
For extensions use [ordinary outer prices](BEYOND_FITTED.md) or
[Boolean prices](BOOLEAN_EXTENSION.md), then
[countable selection](COUNTABLE_EXTENSION.md) for uniqueness.
For absolute continuity across arbitrary σ-frames see the
[finite decomposition](LEBESGUE_DECOMPOSITION.md).

## Notation and change of density

Import `LocaleLean.Integration.LayerDensity` and use `open scoped LocaleIntegral`.
The lighter import `LocaleLean.Integration.Notation` supplies just the notation
and the base horizontal integral. The notation leaves mathlib’s `∫` and `∫⁻`
available with their usual binders. The differential ends the integrand, so
`∫ₗ f + g ∂μ` integrates a sum and `∫ₗ f ∂μ + ∫ₗ g ∂μ` adds two integrals.
Lean may print `∫ₗ[U] f ∂μ` as `∫ₗ f ∂μ.restrict U`.

| Write | Meaning |
|---|---|
| `𝓛₊ X` | `LocaleLean.LowerFunction X` for a σ-frame X |
| `𝟙ₒ U` | `LocaleLean.LowerFunction.indicator U` for an open U |
| `∫ₗ f ∂μ` | `layerIntegral μ f` |
| `∫ₗ[U] f ∂μ` | `layerIntegral (μ.restrict U) f` |
| `g •ₗ μ` | `layerValuation μ g`, the valuation with density g |

```lean
import LocaleLean.Integration.LayerDensity
open LocaleLean.Integration
open scoped LocaleIntegral

variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (f g : 𝓛₊ X)

example (U : X) : (∫ₗ[U] f ∂(g •ₗ μ)) = ∫ₗ[U] g * f ∂μ :=
  layerIntegralOn_density μ U g f

example : f •ₗ (g •ₗ μ) = (g * f) •ₗ μ :=
  layerValuation_density μ g f
```

- `layerIntegral_density μ g f` moves g into the integrand.
  `layerIntegral_step_mul` and `layerIntegral_ofRat_mul` give the rational
  scaling formulas. `layerIntegral_indicator_mul` restricts to an open.
- `layerValuation_pullback` and `layerIntegral_density_pullback` transport the
  density along a measure-preserving σ-frame map.
- [MulComparison.lean](../LocaleLean/LowerReals/MulComparison.lean) provides
  `NonnegFunction.mul`, `NonnegFunction.toLower_mul` and `LowerFunction.evaluate_mul`.
- [LayerDensityComparison.lean](../LocaleLean/Integration/LayerDensityComparison.lean)
  gives `layerValuation_ofSimple` for the old clopen simple theory,
  `layerValuation_ofMeasure` for mathlib’s `withDensity` and
  `layerIntegral_density_eq_lintegral` for the classical integral of a product.

## Products and Tonelli

The tensor `X ⊗σ Y` is the σ-frame of product opens. Its existing definition
takes both frames in the same universe with decidable equality. Classical
instances work. With the product module imported, `open scoped LocaleIntegral`
also gives `μ ⊗ᵥ ν` for `μ.prod ν`. The inner integral eliminates the right
factor. Pulling back along `swap` lets the same operation eliminate the left.

```lean
import LocaleLean.Integration.Tonelli

open LocaleLean.Integration SigmaFrame SigmaFrame.Tensor
open scoped LocaleIntegral

universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  [DecidableEq X] [DecidableEq Y] (μ : SigmaValuation X) (ν : SigmaValuation Y)

example (a : X) (b : Y) : (μ ⊗ᵥ ν) (tmul a b) = μ a * ν b :=
  μ.prod_tmul ν a b

example (f : 𝓛₊ (X ⊗σ Y)) :
    (∫ₗ innerIntegral ν f ∂μ) = ∫ₗ f ∂(μ ⊗ᵥ ν) :=
  layerIntegral_innerIntegral μ ν f

example (f : 𝓛₊ (X ⊗σ Y)) :
    (∫ₗ innerIntegral ν f ∂μ) = ∫ₗ innerIntegral μ (f.pullback swap) ∂ν :=
  tonelli μ ν f

example (f : 𝓛₊ X) (g : 𝓛₊ Y) :
    (∫ₗ f.pullback inl * g.pullback inr ∂(μ ⊗ᵥ ν)) = (∫ₗ f ∂μ) * (∫ₗ g ∂ν) :=
  layerIntegral_prod μ ν f g
```

- `SigmaValuation.prod_unique` identifies any valuation with the specified
  rectangle values. Products preserve finite and probability valuations.
- `innerIntegral_indicator` returns `sectionMass ν W`. Use
  `sectionMass_above_le_iff` to reason about it through rectangles.
  `innerIntegral_supSeq` handles increasing limits.
- `layerValuation_prod` makes the last example local to arbitrary regions.
  Weighting the product by the two separate densities is the product of the
  two weighted valuations.
- Import [TonelliPoint](../LocaleLean/Integration/TonelliPoint.lean) for
  `innerIntegral_above_iff` at a point of X. See [TonelliCantor](../LocaleLean/Integration/TonelliCantor.lean)
  for an example where neither factor has points.

## Signed Fubini

Use `LayerIntegrable μ F` for a two-sided pointfree real function. It says
the horizontal integral of the absolute value is finite. On simple inputs
`SimpleIntegrable.layerIntegrable` supplies the proof and
`signedLayerIntegral_ofSimple` gives the original signed integral.

For differences of nonnegative lower functions, package both parts and
proofs of finite integral in `IntegrablePair μ`. The class `SignedLayer.mk p`
identifies representatives that have the same signed integral on every
open. In particular `p.inner` integrates both parts separately, whereas
`(SignedLayer.mk p).inner` gives the resulting class, independent of p.

```lean
import LocaleLean.Integration.SignedLayerAdd

open LocaleLean.Integration SigmaFrame Reals
open scoped LocaleIntegral

universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  [DecidableEq X] [DecidableEq Y] {μ : SigmaValuation X} {ν : SigmaValuation Y}

example (f : SignedLayer (μ ⊗ᵥ ν)) :
    f.inner.integral = f.flip.inner.integral := fubini f

example (F : C (X ⊗σ Y)) (h : LayerIntegrable (μ ⊗ᵥ ν) F) :
    (signedInnerIntegral h).integral = signedLayerIntegral (μ ⊗ᵥ ν) F h :=
  integral_signedInnerIntegral h

example (F : C (X ⊗σ Y)) (h : LayerIntegrable (μ ⊗ᵥ ν) F) :
    (signedInnerIntegral h).integral = (signedInnerIntegral h.swap).integral :=
  fubini_continuous h

example (F : C (X ⊗σ Y)) (h : LayerIntegrable (μ ⊗ᵥ ν) F) :
    μ.outerSub (infiniteLocus (sectionNorm ν F)) = 0 := h.exceptional_null
```

- `integralOn_inner` in the `SignedLayer` namespace localizes the identity
  to an open of the outer factor and its corresponding cylinder.
- `signedInnerIntegral_at` identifies the canonical representative on
  integrable slices. `not_integrable_slice_iff` detects exceptional points.
  No evaluation of an arbitrary signed class at a point is implied.
- `fubini_random` takes the outer integrals on the respective random
  quotients, assuming finite valuations and fitted σ-frames.
  `SignedLayer.mk_eq_iff_random` tests equality by adding the opposite
  summands on the quotient. `IntegrablePair.random_cover` gives a countable
  family of bounded closed patches whose join is top.
- `SignedLayer.inner_add` and `signedInnerIntegral_add` give additivity on
  classes and on absolutely integrable real inputs, respectively.

See [the exceptional coin stream](LOWER_REALS.md#the-exceptional-coin-stream)
for a worked example.

## Continuous representatives

`SignedLayer.Represents s F` says that the real function F is absolutely
integrable and its class is s. Use `h.integral_eq` to recover the integral.
For finite valuations on fitted σ-frames the following tests can be made
before passing to the random quotient.

```lean
import LocaleLean.Integration.Representative

open LocaleLean LocaleLean.Integration SigmaValuation SigmaSublocale
open scoped LocaleIntegral ENNReal

variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
  [IsFiniteValuation μ] (fit : IsFitted X)
include fit

example (f : 𝓛₊ X) (hf : (∫ₗ f ∂μ) ≠ ⊤) (hs : SeparatedAE μ f) :
    ∃ F : NonnegFunction (Random.ran μ).Quotient,
      F.toLower = f.pullback (SigmaSublocale.Quotient.mkHom (Random.ran μ)) :=
  (exists_toLower_random_iff fit hf).mpr hs

example (p : IntegrablePair μ) (hp : SeparatedAE μ p.pos) (hn : SeparatedAE μ p.neg) :
    ∃! F, ((SignedLayer.mk p).toRandom fit).Represents F :=
  p.unique_rep_random fit hp hn
```

- `locallyBounded_random_iff` tests for an open cover by bounded regions.
  It requires opens U(n) with full-mass union and null overlaps with f > n.
- `SeparatedAE μ f` requires, for every p < q, an open disjoint from f > q
  up to null mass and covering with f > p up to full mass.
  `exists_toLower_random_iff` makes this exact for integrable lower functions.
- `SignedLayer.exists_rep_iff` on a faithful base allows **any** pair in
  the class with separated cuts. A particular pair may fail the test
  before cancellation. `SignedLayer.Represents.unique` gives uniqueness
  for finite faithful valuations.

See [the two games](LOWER_REALS.md#can-we-bound-the-average) for a
continuous representative and a continuous input whose average has none.

## Closed events and signed games

Import `LocaleLean.Integration.RandomTicket` for the full example.

- `SigmaValuation.restrictClosed μ U` assigns V the mass μ(V) − μ(U ⊓ V).
  In `LocaleLean.Integration`, `closedIndicator_integralOn` realizes this
  valuation by a signed class. `restrictClosed_density_iff` characterizes
  existence of a nonnegative lower density for finite faithful μ.
- `CantorSpace.RandomTicket.average_indicator` samples any random Cantor
  open indicator using a nonnegative continuous payoff on two factors.
- `CantorSpace.NoAlarm.game_loss_pos` applies to any auxiliary valuation.
  `CantorSpace.RandomTicket.no_alarm_game` constructs games with the same
  average and arbitrarily small positive expected losses on two copies
  of random Cantor space. See [the rules and proof](SIGNED_GAMES.md).

## Pointfree L1 and converse Fubini

With `open scoped LocaleIntegral`, `L¹ₗ μ` denotes `SignedLayer μ`.
The norm is real-valued. `s.variation` is its nonnegative extended-real
value, useful when comparing with `∫ₗ`.

```lean
import LocaleLean.Integration.ConverseFubini
import LocaleLean.Integration.L1Random
import LocaleLean.Integration.L1Tests

open LocaleLean LocaleLean.Integration SigmaFrame UniformSpace
open scoped LocaleIntegral ENNReal

noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

example : CompleteSpace (L¹ₗ μ) := inferInstance
example : NormedSpace ℝ (L¹ₗ μ) := inferInstance

example (base : ClopenGenerated X) :
    Completion (SignedLayer.tables μ) ≃ᵢ L¹ₗ μ :=
  SignedLayer.completionEquiv μ base

example (s : L¹ₗ μ) (base : ClopenGenerated X) :
    ‖s‖ = ⨆ U : X, 2 * s.integralOn U - s.integral :=
  s.norm_eq_iSup base

example [SigmaValuation.IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X) :
    L¹ₗ μ ≃ₗᵢ[ℝ] L¹ₗ (Random.quotientValuation μ fit) :=
  SignedLayer.randomEquiv μ fit

example [DecidableEq X] [DecidableEq Y] (s : L¹ₗ μ) (base : ClopenGenerated X)
    (t : GeometricTickets ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Reals.C (X ⊗σ Y), ∃ h : LayerIntegrable (μ ⊗ᵥ ν) F,
      signedInnerIntegral h = s ∧
      (∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν)).toReal < ‖s‖ + ε :=
  (s.norm_lt_iff_game base t _).mp (lt_add_of_pos_right _ hε)

end
```

- `SignedLayer.ofSimple` takes a proof of `SimpleIntegrable`.
  `dist_ofSimple` computes distance by the original simple integral.
  `dense_tables` and `ext_on_tables` give approximation and uniqueness.
- `SignedLayer.integralOnL μ U` and `SignedLayer.innerL μ ν` are continuous
  real-linear contractions. `innerL_image_ball` proves surjectivity on
  open balls under the same assumptions as converse Fubini.
- `GeometricTickets.realize` samples any nonnegative lower function with
  one continuous payoff that works for every outer valuation.
  `GeometricTickets.average` proves exact equality of lower functions
  for integrable inputs with a finite faithful outer valuation.
- Import `LocaleLean.Integration.L1Cantor` for `CantorSpace.firstHeadTickets`,
  `CantorSpace.converse_fubini`, `CantorSpace.converse_lower` and
  `CantorSpace.NoAlarm.sharp_budget`.

See [the construction and hypotheses](POINTFREE_L1.md).

## Conditional expectation and martingales

An `Observation μ` is a finite partition by positive-mass opens.
`P.Refines Q` puts the finer partition first. Use `P.condExp` for one
report and `F.condExp` for all the information in an increasing sequence.
Both are continuous linear projections. For a [worked example](MARTINGALES.md)
see the no-alarm prices.

```lean
import LocaleLean.Integration.NoAlarmMartingale
import LocaleLean.Integration.ValuationDerivative

open LocaleLean.Integration SigmaValuation Filter
open scoped LocaleIntegral Topology

variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (P : Observation μ) (F : ObservationFiltration μ) (x : L¹ₗ μ)

example : ‖P.condExp x‖ ≤ ‖x‖ := P.norm_condExp_le x
example {U : X} (h : P.Decides U) :
    (P.condExp x).integralOn U = x.integralOn U := P.integralOn_condExp x h

example : F.Martingale (F.prices x) := F.martingale_prices x
example : Tendsto (F.prices x) atTop (𝓝 (F.condExp x)) := F.tendsto_condExp x
example (gen : F.Generates) : Tendsto (F.prices x) atTop (𝓝 x) := F.tendsto_prices gen x

example {s : ℕ → L¹ₗ μ} (hs : F.Martingale s) (hu : F.UniformlyIntegrable s) :
    ∃ y, Tendsto s atTop (𝓝 y) ∧ F.prices y = s := hs.converges hu

example (ν : SigmaValuation X) [IsFiniteValuation ν] (gen : F.Generates) :
    (∃ y : L¹ₗ μ, ∀ U, y.integralOn U = (ν U).toReal) ↔
      F.UniformlyIntegrable (F.ratioProcess ν) := F.density_iff ν gen

open CantorSpace
example : Tendsto (coinReports.prices NoAlarm.prize) atTop (𝓝 NoAlarm.prize) :=
  NoAlarm.recovers_prize
```

- `Observation.Refines.coarse_fine` and `fine_coarse` give both tower laws.
- `ObservationFiltration.Martingale.uniform_iff` characterizes uniform
  integrability by the existence of a terminal L¹ prize.
- `F.maximal_le x t` bounds the mass of the union of all reports quoting
  more than t in absolute value. `F.almost_uniform x` uses a single
  exceptional open for all tolerances. `hs.almost_uniform hu` handles
  general uniformly integrable martingales.
- `F.density_of_dominated` gives existence and uniqueness under a common
  upper bound on the observed ratios and the generation hypothesis.

### Almost sure convergence with an L¹ bound

The [proof from clippings](MARTINGALES.md#almost-sure-convergence-from-the-clippings)
uses the same finite observations. `AlmostUniformly` tests the proposed
limit on all finer cells. `divergence` captures persistent oscillations
intrinsically, independently of the proposed limit.

```lean
import LocaleLean.Integration.DoubleOrNothing

open LocaleLean.Integration SigmaValuation Filter
open scoped LocaleIntegral Topology

variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} (hs : F.Martingale s)
  {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B)

include hs hb in
example : ∃ x, ‖x‖ ≤ B ∧ F.condExp x = x ∧ F.AlmostUniformly s x :=
  hs.almost_sure hb

include hs hb in
example : μ.outerSub (F.divergence s) = 0 := hs.outerSub_divergence hb

include hs in
example {x : L¹ₗ μ} (fx : F.condExp x = x) (hx : F.AlmostUniformly s x) :
    Tendsto s atTop (𝓝 x) ↔ F.UniformlyIntegrable s :=
  hs.tendsto_iff_uniform fx hx
```

Use `hs.existsUnique_limit hb` for uniqueness in the range of the final
projection. `hs.almost_uniform_of_bounded hb hd` gives a direct comparison
of earlier and later quotes without mentioning the limit. For a strict
separation from L¹ convergence see `CantorSpace.DoubleOrNothing`, especially
`clipped_limit`, `almost_sure_zero`, and `not_cauchy`.

## Almost sure laws and null sublocales

Use [tail laws](ALMOST_SURE_LAWS.md) when a violation has an open
witness. The first index of `A` is a requirement, the second a deadline.
`A k N` reports a violation of requirement k at or after time N.
`TailLaw.null_iff_deadlines` supplies an increasing clopen cover and a
budget on its complements. `TailLaw.remove_of_cover` also eliminates the
old exception. A single lower price bounded by one suffices.

```lean
import LocaleLean.Integration.LimitDescent
import LocaleLean.Integration.RadonNikodym
import LocaleLean.Integration.RandomFrequency
import LocaleLean.Integration.SharedSurvivors
import LocaleLean.Integration.BiasSeparation
import LocaleLean.Integration.DelayedBet

open LocaleLean.Integration SigmaValuation
open scoped LocaleIntegral

variable {X : Type*} [SigmaFrame X] (μ ν : SigmaValuation X)
  [IsFiniteValuation μ] [IsFiniteValuation ν]
  (fit : SigmaSublocale.IsFitted X)

include fit in
example (Z : SigmaSublocale X) (h : Z ≤ Random.ran μ) :
    μ.outerSub Z = 0 ↔
      ¬ ∃ ρ : SigmaValuation Z.Quotient, IsProbabilityValuation ρ :=
  Random.null_inside_ran_iff_no_probability μ fit Z h

include fit in
example :
    (∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal) ↔
    ∀ Z, μ.outerSub Z = 0 → ν.outerSub Z = 0 :=
  density_iff_null μ ν fit

include fit in
example (A : ℕ → ℕ → X) (ha : ∀ k, Antitone (A k))
    (hz : μ.outerSub (TailLaw.exception A) = 0) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1),
      SigmaSublocale.pullback (Conditioning.base fit
        (Conditioning.boundedPrice μ f hf)) (TailLaw.exception A) = ⊥ := by
  obtain ⟨f, hf, _, _, _, _, cover, good⟩ :=
    (TailLaw.null_iff_deadlines fit ha).mp hz
  exact ⟨f, hf, TailLaw.remove_of_cover cover (fun i => (good i).2.2)⟩

#check ObservationFiltration.martingales_continuous
#check CantorSpace.Frequency.strong_law_local
#check CantorSpace.RareBlocks.strictly_larger
#check Random.CommonSupport.cantor
#check CantorSpace.Frequency.simultaneous_le_iff
#check CantorSpace.Frequency.exceptBias_visits
#check CantorSpace.DelayedBet.full_iff_bounded
```

| Question | Other entry points |
|---|---|
| [What is exact on Ran?](ALMOST_SURE_LAWS.md#positive-witnesses-already-work-on-ran) | `Random.implication_iff_null`, `CantorSpace.Words.waiting`, `CantorSpace.Frequency.fair_cover` |
| [How does a deadline give a real limit?](ALMOST_SURE_LAWS.md#a-deadline-can-give-a-continuous-real-for-free) | `ObservationFiltration.version_of_deadlines`, `ObservationFiltration.RealOn` |
| [Which swing bounds suffice?](LOCAL_CONVERGENCE.md#the-local-cauchy-criterion) | `ObservationFiltration.Martingale.locally_cauchy_iff`, `ObservationFiltration.Martingale.cover_cauchy_iff`, `ObservationFiltration.LocallyCauchy.version` |
| [Which simultaneous laws imply another?](COIN_FREQUENCIES.md#why-closed-restrictions-suffice) | `SigmaSublocale.iInf_le_iff_saturated`, `Random.CommonSupport.cantor`, `CantorSpace.Frequency.simultaneous_le_iff` |
| [What do frequency tests miss?](COIN_FREQUENCIES.md#one-test-for-each-missing-bias) | In `CantorSpace.Frequency`, see `frequency_without_randomness`, `exceptBias_disjoint`, `exceptBias_visits`, `exceptBias_null`, `exceptBias_no_law`. |
| [What does one fair bet decide?](LOCAL_CONVERGENCE.md#a-single-delayed-bet) | In `CantorSpace.DelayedBet`, see `empty_divergence`, `no_half_deadline`, `local_iff`, `full_iff_bounded`. |
| [Can the cover depend on precision?](LOCAL_CONVERGENCE.md) | `CantorSpace.Stake.fair`, `CantorSpace.Stake.continuous_limit`, `CantorSpace.Stake.empty_divergence`, `CantorSpace.Stake.late_change` |
| [How many extra answers suffice?](LOCAL_CONVERGENCE.md#how-many-extra-answers-are-enough) | `Conditioning.finite_bits_patch`, `CantorSpace.Stake.finite_bits`, `CantorSpace.Stake.cheap_integer` |
| [Finite decisions and unbounded reports](PROBABILITY_ZERO.md#how-much-does-one-observation-reveal) | `Conditioning.finite_reflects`, `Search.mean_eq_sum_tails`, `Conditioning.cheap_removal`, `TailLaw.cheap_deadlines` |
| [What does a fixed display miss?](ALMOST_SURE_LAWS.md#revealing-the-limit-can-leave-dense-divergence) | `CantorSpace.CountablePrices.empty_without_deadlines`, `CantorSpace.CountablePrices.displayed_limit` |
| [Which regions have zero mass?](PROBABILITY_ZERO.md) | `Random.null_iff_no_closed`, `Random.null_iff_no_probability`, `Conditioning.null_iff_infinite`, `Conditioning.null_iff_bounded_price` |
| [Which exceptions can be isolated exactly?](EXACT_EXCEPTIONS.md) | `TailLaw.exact_exception`, `TailLaw.countable_errors_iff`, `Conditioning.le_null_iff_removal`, `CantorSpace.NullPieces.no_gdelta_inside` |
| [How much do null parts determine?](PROBABILITY_ZERO.md#every-region-is-determined-by-its-null-parts) | `CantorSpace.NullPieces.separates`, `CantorSpace.NullPieces.join_null`, `SigmaValuation.outerSub_iSup_null` |
| [Reconstruction and symmetries](NULL_RECONSTRUCTION.md) | `CantorSpace.NullPieces.reconstruction`, `Order.BoundedJoinIdeal.extends_iff`, `CantorSpace.NullPieces.extend_unique`, `CantorSpace.NullPieces.exists_nonobservable_symmetry` |
| [Boolean pieces and observables](BOOLEAN_RECONSTRUCTION.md) | `SigmaSublocale.BooleanOrder.fromRelation`, `SigmaValuation.logicOnNullJoin`, `CantorSpace.NullPieces.marked_opens`, `CantorSpace.NullPieces.marked_iff` |
| [Dense exact exceptions](DENSE_RECONSTRUCTION.md) | `CantorSpace.NullPieces.fromDenseExact`, `CantorSpace.NullPieces.fromDenseExact_mark`, `CantorSpace.NullPieces.denseExactEquiv`, `SigmaValuation.FiniteLaw.exact_decomposition` |
| [Intervals and self-maps](INTERVALS.md) | `SigmaSublocale.witness_iff_presentable`, `CantorSpace.NullPieces.copy_iff_relative`, `CantorSpace.NullPieces.CopyInterval.priced`, `CantorSpace.NullPieces.erase_orders` |
| [Zero increments](RELATIVE_NULLS.md) | `SigmaValuation.relativeFilters`, `SigmaValuation.samePriceIdeals`, `SigmaValuation.modularInterval_iff_law`, `SigmaValuation.samePrice_intrinsic` |
| [Quotient laws](QUOTIENT_LAWS.md) | `SigmaValuation.FiniteLaw.quotientLaws`, `SigmaValuation.FiniteLaw.faithful_iff_regular`, `SigmaValuation.RegionLaw.quotientIso` |
| [Internal rarity](INTERNAL_RARITY.md) | `SigmaValuation.RegularAvoidance.intrinsicRecovery`, `SigmaValuation.RegularAvoidance.intrinsicIso`, `SigmaValuation.RegularAvoidance.antichain_avoiding` |
| [Small cuts](LOCAL_CUTS.md) and [markings](UPPER_MARKINGS.md) | `Order.IntervalWitness.cut_recovery`, `Order.Markings.classify`, `CantorSpace.NullPieces.Separation.priced_iff` |
| [Upper lifts](UPPER_EXTENSIONS.md) and [counterexamples](BOUNDARY_TWINS.md) | `CantorSpace.NullPieces.Separation.incoming_iff`, `CantorSpace.NullPieces.Separation.twins`, `CantorSpace.NullPieces.Separation.Spectra.examples` |
| [Order of markings](MARKING_ORDER.md) | `CantorSpace.NullPieces.Separation.countable_iff`, `CantorSpace.NullPieces.Separation.between`, `CantorSpace.NullPieces.Separation.price_count` |
| [Test numbers](TEST_SPECTRUM.md) and [products](NULL_PRODUCTS.md) | `SigmaSublocale.exact_size_iff`, `Order.CutFamily.exactProduct`, `SigmaValuation.RegularAvoidance.realize_size`, `SigmaValuation.RegularAvoidance.exact_free`, `SigmaValuation.RegularAvoidance.strict_gap` |
| [Faithful realizations](FAITHFUL_OBSTRUCTION.md) | `CantorSpace.NullPieces.Rows.faithful_iff`, `CantorSpace.NullPieces.Rows.unrestricted` |
| [Atoms, exact exceptions and laws](NULL_RECONSTRUCTION.md) | `SigmaValuation.nullIntervalIso`, `SigmaValuation.le_join_null_iff`, `SigmaSublocale.null_gdelta_iff`, `SigmaValuation.finiteLawEquiv` |
| [What can be priced at zero?](CONDITIONING_AT_ZERO.md) | `AtZero.steer`, `CantorSpace.RareBlocks.opposite_prices`, `ClopenPrice.null_iff`, `CantorSpace.NullPieces.unattained` |
| [Which laws can be imitated?](LIMITING_PRICES.md) | `AtZero.clopen_limit_iff`, `AtZero.limits_iff_adherence`, `AtZero.matches_iff`, `CantorSpace.RareBlocks.any_clopen_law` |
| [Must some open price oscillate?](LIMITING_PRICES.md#one-cheap-open-bet-must-swing) | `AtZero.open_oscillation`, `AtZero.Approach.oscillation`, `CantorSpace.RareBlocks.fair_oscillation` |
| [Independent or copied?](JOINT_RANDOMNESS.md) | In `CantorSpace.Joint` use `ran_copied`, `diagonal_has_law`, `independent_price`, `copied_price`, `same_reports`, `joint_comparison`, `spatial_comparison` |
| [What happens after n matches?](JOINT_RANDOMNESS.md#conditioning-on-longer-matches) | In `CantorSpace.Joint` use `mean_firstDisagreement`, `diagonal_limits`, `matching_converges`, `no_clopen_limit_on_joint`, `parity_prices`, `parity_is_new` |
| [Any countable list or all clopens?](COUNTABLE_TESTS.md) | `ClopenPrice.sequential_limit`, `AtZero.all_clopens_iff`, `CantorSpace.RareBlocks.any_countable_prices`, `CantorSpace.RareBlocks.all_prices_iff` |
| [Arbitrary patterns on one schedule](COUNTABLE_TESTS.md#a-single-schedule-for-every-binary-pattern) | `Search.blocks`, `Search.no_escape`, `AtZero.patterns`, `CantorSpace.Joint.disagreement_patterns`, `CantorSpace.RareBlocks.countable_and_patterns` |
| [What survives a change of law?](CHANGE_OF_LAW.md) | `Random.ran_le_iff_full`, `density_iff_ran_le`, `ObservationFiltration.uniform_ratios_iff` |

## Learning under misspecification

[Learning with a missing model](MISSPECIFIED_LEARNING.md) separates
forecasting, diagnosing membership and giving a local deadline. For a
fixed report, prices refer to a fresh iid future.

```lean
import LocaleLean.Integration.ModelTests

open CantorSpace.Learning CantorSpace.Frequency

example (S : Set InteriorBias) :
    (∃ T : Test, T.Advantage S) ↔ IsGδ S ∧ IsGδ Sᶜ :=
  (advantage_iff S).trans (identifies_iff S)

#check Learner.learns
#check uniform_settlement
#check all_opens_iff
#check models_mass
#check local_learning
#check Test.Identifies.dense_errors
#check Test.Identifies.local_rejection
```

## Continuous conditioning

Use [the conditional law](CONTINUOUS_CONDITIONING.md) for all open events
of a hidden experiment. The type `Experiment μ τ` packages the observation
map, its marginal identity and a generating filtration on the reports.

```lean
import LocaleLean.Integration.ConditioningCalibration

open LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice Reals
open scoped LocaleIntegral
universe u
variable {X Z : Type u} [SigmaFrame X] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {τ : SigmaValuation Z}
  (D : Experiment μ τ) (fit : SigmaSublocale.IsFitted X)
  (hμ : Random.IsFaithful μ)

include hμ in
example (E : Z) (U : X) :
    ((D.chance fit hμ E).toLower •ₗ law fit D.density) (base fit D.density U) =
      τ (E ⊓ D.observe U) :=
  D.calibrate fit hμ E U

include hμ in
example {E : ℕ → Z} (he : Monotone E) (q : ℚ) :
    D.prob fit (σSup E) (upperRay q) =
      σSup (fun n => D.prob fit (E n) (upperRay q)) :=
  D.increasing_cut fit hμ he q
```

- `D.prob fit E` is a continuous pointfree real function on `D.Reports fit`.
  `D.chance fit hμ E` bundles its nonnegativity.
- `D.unique` tests a proposed continuous probability against the old
  reports alone. `D.factors_of_calibrated` and `D.map_prob` compare with
  other faithful fitted determining refinements.
- `D.factors_iff_decides` characterizes the entire refinement by open
  complements for the old reports. `D.reports_iso` compares experiments
  sharing the same report law. `D.realizes_all` gives unique versions of
  arbitrary signed report prices.
- To request just a family `s : ι → L¹ₗ μ`, use `Space fit s`,
  `law fit s`, `base fit s` and `readout fit s i`. The `factors` theorem
  takes versions of the transported classes. `oneEvent μ U` specializes
  to a single missing complement. See [the alarm](../LocaleLean/Integration/NoAlarmConditioning.lean).

## Observers and certification

See [the survey](OBSERVERS.md) for the hypotheses and
[the task space](TASK_LOCALE.md) for the order of nuclei.
Each file is under `LocaleLean.Integration`. The names below
use that namespace.

| Question | Import | Entry points |
|---|---|---|
| Common local answer tables | `ObserverFrame` | `Certification.common_iff_tables`, `Conditioning.ObservationInterior.common_iff_events`, `Conditioning.ObservationInterior.meet_reports` |
| Exact or binary answers | `JointAnswers`, `BinaryPromotion` | `EventTask.exact_promotion_iff`, `Certification.measured_binary_iff` |
| Increasing deadlines | `Certification`, `SolutionOrder` | `Certification.common_iff_eventually`, `Certification.increasing_iff`, `TailLaw.solution_order` |
| Order of fitted observers | `ObserverLattice` | `TailLaw.Observer`, `TailLaw.Observer.join_reports`, `TailLaw.Observer.meet_reports` |
| Weakest fitted solution | `TaskRefinements`, `TracePatches` | `EventTask.traces_iff`, `EventTask.least_iff`, `EventTask.least_patches_iff` |
| Specified decisions or real prices | `DecisionCore`, `PriceCore`, `LabelPrice` | `Conditioning.HullPlacement.priceGenerated_iff_regular`, `label_price`, `EventTask.least_prices_iff` |
| Compare feasible tasks | `TaskImplication`, `TaskLocale` | `EventTask.implication_iff`, `EventTask.box_le_iff_binary`, `EventTask.least_iff_open`, `EventTask.change_base` |
| Compare infinite joins | `LogicJoins`, `StakeLogic` | `EventTask.joins_iff_fullPieces`, `EventTask.chains_iff_fullPieces`, `CantorSpace.Stake.logic_gap` |
| Conditional expectations and towers | `ConditionalClass`, `ConditionalTower` | `Conditioning.expect`, `Conditioning.expect_comp`, `Conditioning.Kernel.tower` |
| Successive price requests | `Acquisition` | `Conditioning.HullPlacement.interval`, `Conditioning.HullPlacement.successive_iso` |

[Martingale observers](MARTINGALE_OBSERVERS.md) gives the quantifiers
for the following entry points in `ObservationFiltration`.

| Import | Entry points |
|---|---|
| `OneJump`, `MartingaleObserver` | `OneJump.deadlines_iff`, `OneJump.least`, `CantorSpace.AlarmBet.no_universal_patch` |
| `ContinuousLimit`, `UniformPrice` | `Martingale.local_iff_continuous`, `Generates.common_iff` |
| `CompactnessTest` | `Generates.compactness_test`, `Generates.locallyCompact_iff_martingales` |
| `AdaptedPrices`, `IntegerPayoffs` | `exists_generating_iff`, `Generates.adapt_iff`, `Generates.cheap_iff_locallyCompact` |
| `LocalFiltration`, `WeakerFiltrations` | `locallySubordinate_iff`, `descending`, `no_minimal_common` |

## Iteration

[Full and selective iteration](CONDITIONING_ITERATION.md) use the same
`Space` construction. The import below includes the concrete alarm game.
For the general stabilization theorem alone, import
`LocaleLean.Integration.ConditioningIteration`.

```lean
import LocaleLean.Integration.AlarmHierarchy

open LocaleLean.Integration LocaleLean.Integration.Conditioning SigmaValuation
open scoped LocaleIntegral
universe u v
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X)
  [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)

example : ComplementedLattice (Full μ fit) := full_boolean μ fit

example : Function.Bijective (step (fullLaw μ fit) (full_fitted μ fit)) :=
  idempotent μ fit

example {ι : Type v} (t : ι → L¹ₗ (fullLaw μ fit)) :
    Function.Bijective (base (full_fitted μ fit) t) :=
  stable_after_deciding fit (SignedLayer.event μ) (step_decides μ fit) t

open CantorSpace CantorSpace.NoAlarm CantorSpace.RareBlocks

example (S T : Set ℕ) :
    tests randomValuation random_fitted localAlarm S ⊆
      tests randomValuation random_fitted localAlarm T ↔ S ⊆ T :=
  tests_order S T
```

Use `second_inverse` for the inverse σ-frame homomorphism and mass identity.
`Experiment.stable` handles a second family of prices after conditioning.
`insert_iso` compares a new request on a partial refinement with enlarging
the original family. `fresh_complement` exhibits a missing test at each step
of the alarm hierarchy.

## Measure algebra

The [comparison](MEASURE_ALGEBRA.md) identifies the full refinement with
measurable events modulo null differences. For the general Borel results
alone, import `LocaleLean.Integration.MeasureAlgebraComparison`. The example
below includes the interiors on the fair-coin algebra.

```lean
import LocaleLean.Integration.CantorMeasureAlgebra

open LocaleLean.Integration LocaleLean.Integration.Conditioning
open MeasureTheory TopologicalSpace
noncomputable section
universe u
variable {Ω : Type u} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  (m : Measure Ω) [IsFiniteMeasure m] (fit : SigmaSublocale.IsFitted (Opens Ω))

example : Full (SigmaValuation.ofMeasure m) fit ≃o MeasureAlgebra m :=
  MeasureAlgebra.borelEquiv m fit

example : (Random.ran (SigmaValuation.ofMeasure m)).Quotient ≃o
    (MeasureAlgebra.borelPresentation m).marking :=
  MeasureAlgebra.ranEquivMarked m fit

open CantorSpace.EventLogic

example (S T : Set ℕ) : (selected S).interior ≤ (selected T).interior ↔ S ⊆ T :=
  interior_order S T

end
```

- `MeasureAlgebra.borelEquiv_open` computes the map on old opens.
  `borelEquiv_unique` characterizes it among σ-frame maps. Use
  `fromRandom` or `afterPrices` to start from an intermediate refinement.
- `Conditioning.fullPresentation μ fit` gives the pointfree presentation
  without choosing a space of outcomes. For a presentation `p`, use
  `p.comparison fit` and `p.inverse fit` for the σ-frame maps.
- Import `LocaleLean.Integration.ObservationInterior` for `p.interior`.
  Its fixed points are `p.marking` by `p.interior_eq_iff`.
  `p.mapsTo_iff` and `p.measured_lift_iff` characterize the maps that
  restrict to the observable logics. `p.extend_map` goes the other way.

## Interior representation

The [representation theorem](INTERIOR_REPRESENTATION.md) and the boundary
and price comparisons require no sample space.

```lean
import LocaleLean.Integration.ObservationBoundary

open LocaleLean.Integration.Conditioning SigmaValuation
universe u
variable {B : Type u} [SigmaFrame B] (ν : SigmaValuation B)
  [IsProbabilityValuation ν] (faithful : Random.IsFaithful ν)
  (boolean : ComplementedLattice B) (I J : ObservationInterior B)

include faithful boolean in
example : I.Arises ν ↔ I.ClosedDense ∧ I.RelativeSeparation :=
  I.arises_iff faithful boolean

include faithful in
example : I.box ≤ J.box ↔ ∀ A, ν (I.box A) ≤ ν (J.box A) :=
  I.box_le_iff_mass J faithful

noncomputable example (dense : I.ClosedDense) (sep : I.RelativeSeparation) :
    Full (I.law ν) (I.fitted faithful sep) ≃o B :=
  I.fullEquiv faithful boolean dense sep
```

Use `I.Reports` for the fixed events, `I.incl` for the inclusion and
`I.law ν` for their valuation. The theorem `I.ran_eq_top` shows that
taking Ran leaves the reconstructed reports unchanged. The comparison
`I.fullEquiv` fixes all reports by `I.fullEquiv_step` and preserves
mass by `I.fullEquiv_mass`. With `[ComplementedLattice B]`, use
`I.boundary A` and `I.box_of_boundary A` for the undecided region and
reconstruction. Import `LocaleLean.Integration.InteriorExamples` for
the independence examples.

## Certified bets

The [numerical characterization](CERTIFIED_BETS.md) works directly on
Boolean bets, including distinct tickets agreeing almost surely.

```lean
import LocaleLean.Integration.PriceRecovery

open LocaleLean.Integration.Conditioning SigmaValuation
open scoped ENNReal
universe u
variable {B : Type u} [SigmaFrame B] [hc : ComplementedLattice B]
  {p : SigmaValuation B} [IsProbabilityValuation p] {c : B → ℝ≥0∞}

example : Bets.Tests p c ↔ Bets.Realized p c :=
  Bets.numerical_iff hc

example (h : Bets.Tests p c) : Bets.recover c = p :=
  h.recover_price

example (h : Bets.Tests p c) (A : B) :
    ∃ U, c U = p U ∧ p (U ⊓ A) = p U ∧ p U = c A :=
  (h.toPricing.attained A).1

example (h : Bets.Tests p c) (q : SigmaValuation B) [IsProbabilityValuation q]
    (dom : ∀ A, c A ≤ q A) : p = q :=
  h.unique_dominating q dom
```

Use `Bets.pair_iff` for two unbundled price functions and
`Bets.certified_iff` for a certified price alone. `Bets.tests_iff_max`
expresses the rules with an attained maximum. On a faithful algebra,
`Bets.tests_iff` gives the unique observation interior, and
`h.toPricing.interior faithful` constructs it. For general tickets,
`Bets.ticket p` maps them into `Bets.Events p`, the quotient by null
differences. Import `LocaleLean.Integration.BetExamples` for the coin game.

## Betting strategies

The [Dutch-book games](DUTCH_BOOKS.md) combine a defense at posted
prices with two challenges in which the trader must supply a hedge.

```lean
import LocaleLean.Integration.CommittedHedge

open LocaleLean.Integration.Conditioning.Bets SigmaValuation
open scoped ENNReal
universe u
variable {B : Type u} [SigmaFrame B] [ComplementedLattice B]
  {p : SigmaValuation B} [IsProbabilityValuation p] {c : B → ℝ≥0∞}

example : Game p c ↔ Realized p c := game_iff

example (h : Game p c) (A : B) {r : ℝ} (hr : 0 ≤ r) :
    (∃ C, CoverTrade p c A r C) ↔ r < (p A).toReal :=
  h.discount_iff A hr

example (h : Game p c) :
    (∀ A, c A = p A → Committed p c A) ↔ c = p :=
  (dealer_iff.mp h.1).all_committed_iff (game_iff_tests.mp h).coverage
```

Use `dealer_iff` for the two-ticket game and `dealer_iff_defensible`
for its equivalence to defense against arbitrary finite portfolios with
a published settlement policy. `CoverTrade.sure` and `ResaleTrade.sure`
give uniform gains on all settlement regions. `Pricing.best_sale`
determines the maximum resale price and `Pricing.counter` gives the
customer's response to an early hedge. Import
`LocaleLean.Integration.DutchBookExamples` for the coin applications.

## Horizontal integration

Import `LocaleLean.Integration.Layer` and open `LocaleLean` and
`LocaleLean.Integration`. See [the lower-real notes](LOWER_REALS.md) for
the threshold representation and examples.

- `layerIntegral_indicator μ U` gives μ U for every open. For rational heights
  use `layerIntegral_step`. Both formulas allow infinite mass.
- `layerIntegral_supSeq μ hf` commutes integration with `LowerFunction.supSeq f`
  given `hf : Monotone f`. Use `layerIntegral_mono` for order and
  `layerIntegral_pullback` for a measure-preserving σ-frame map.
- `layerValuation μ f U` integrates over U and is a σ-valuation in U.
- Import [LayerAdd.lean](../LocaleLean/Integration/LayerAdd.lean) for
  `layerIntegral_add μ f g`, `layerValuation_add μ f g U`, `layerIntegral_sum`
  and `layerIntegral_supSeq_sum`. All allow overlap and infinite values.
  `layerIntegralHom μ` packages the integral as an additive monoid homomorphism.
- Import `LocaleLean.LowerReals.AddComparison` for `NonnegFunction.toLower_add`
  and `LowerFunction.evaluate_add`. The former works on any σ-frame.
- Import `LocaleLean.Integration.LayerComparison` for `layerIntegral_ofSimple`,
  `nonnegIntegral_le_layerIntegral` and `layerIntegral_eq_nonnegIntegral`.
  Only the equality for general bundled inputs requires a probability valuation
  and a proof of `UniformSimple f.toC`.
- Import `LocaleLean.Integration.LayerSpatial` for `layerIntegral_eq_lintegral μ f`.
  For a Borel measure μ, integrating f against `SigmaValuation.ofMeasure μ`
  agrees with integrating `f.evaluate` against μ in mathlib.

For example, the expected number of successful tests counts every success,
including simultaneous ones.

```lean
import LocaleLean.Integration.LayerAdd
open LocaleLean LocaleLean.Integration LowerFunction

example {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (U V : X) :
    layerIntegral μ (indicator U + indicator V) = μ U + μ V := by
  rw [layerIntegral_add, layerIntegral_indicator, layerIntegral_indicator]
```

## Constructing the nonnegative input

Import [Nonnegative.lean](../LocaleLean/Integration/Nonnegative.lean).
`NonnegFunction X` contains the original function `toC : Reals.C X` and a proof
`nonneg : Reals.C.AnLE' 0 toC`. Comparisons between bundles use analytic order.

- `NonnegFunction.mk F hF` packages an existing function with its proof.
- `NonnegFunction.ofSimple hF` packages a nonnegative simple function.
- `NonnegFunction.char S` packages a clopen indicator.
- `NonnegFunction.ofReal r hr` packages a nonnegative real constant.
- `NonnegFunction.posPart F` and `NonnegFunction.abs F` explicitly change the
  function to its positive part or magnitude.
- `f.add g` preserves nonnegativity. This is a domain operation; it does not
  assert additivity of the lower integral on arbitrary σ-frames.

The zero function is bundled as `0`. Every bundled input has at least one
admissible simple minorant, namely zero. Its integral can still be zero for
substantive reasons, including an insufficient approximation family.

[NonnegativeCantor.lean](../LocaleLean/Integration/NonnegativeCantor.lean) additionally
provides `NonnegFunction.ofContinuous f hf hn` for an ordinary continuous function
on a topological space with a pointwise nonnegativity proof. In its Cantor
specialization, additivity and comparison need no separate positivity arguments.
The underlying functions are finite real-valued. Use `NonnegFunction.toLower`
to retain only the strict lower bounds.

## Compatibility and restriction

`nonnegIntegral_eq_lowerIntegral` and `nonnegIntegral_mk` identify the new front
end with `lowerIntegral`. `nonnegIntegral_ofSimple` and `nonnegIntegral_char`
recover the old simple and indicator formulas, including infinite integral values.
`nonnegIntegral_mono` and `nonnegIntegral_le_iff` give the order and bound APIs.

For Cantor functions and finite Borel measures:

- `nonnegIntegral_eq_lintegral` compares with the classical nonnegative integral.
- `nonnegIntegral_eq_continuousExpectation` specializes to fair coins.
- `nonnegIntegral_add` gives nonnegative additivity in this spatial setting.
- `integralValuation_eq_nonnegIntegral` identifies the indefinite valuation on
  an open `U` with `nonnegIntegral (μ.restrict U) f`.

For signed simples, use `signedSimpleIntegralOn`; its hypotheses can be local to
the region. For continuous signed Cantor functions, use the restricted finite
measure with `spatialIntegral`. Broader signed-locale region integration remains
outside this spatial interface.

## The old total definition remains available

`lowerIntegral μ F` accepts an unbundled function. If `F` is not analytically
nonnegative, its family of nonnegative simple minorants is empty and the value
is zero—even if some ordinary values of `F` are positive. It is not the integral
of the positive part and is not a signed integral.

Use the bundled front end when clopen minorants are intended. For horizontal
integration use `layerIntegral μ f.toLower` on a nonnegative bundle. Use the signed
interfaces for signed integration. If taking the positive part is intended,
write that transformation explicitly.

These conventions clarify the input domain; they do not solve the general
clopen-approximation obstruction. See [the tracker](../FEATURE_TRACKER.md) for
the integration milestones and their hypotheses, and the
[spatial scope decision](decisions/SPATIAL_CONVERGENCE.md) for current convergence
hypotheses.

## Transport through a measure-preserving map

Import `LocaleLean.Integration.Pullback`. For `h : X →σ Y`, source valuation `μ`
and target valuation `ν`, supply `hm : ∀ a, ν (h a) = μ a`.

- `IsSimple.pullback` and `IsNonnegSimple.pullback` transport the function class.
- `simpleIntegral_pullback` preserves nonnegative simple integrals, including infinity.
- `SimpleIntegrable.pullback` transfers absolute integrability.
- `simpleIntegrable_pullback_iff` gives equivalence when the source function is simple.
- `signedSimpleIntegral_pullback` preserves signed simple integrals.

These results do not require finite total mass. Import
`LocaleLean.Integration.RandomQuotient` for `Random.simpleIntegral_quotient`,
`Random.simpleIntegrable_quotient` and `Random.signedSimpleIntegral_quotient`.
Those generic specializations require a finite source valuation and an explicit
proof that the source σ-frame is fitted.

For Cantor space, import `LocaleLean.Integration.RandomCantor`: fittedness is
proved, and `CantorSpace.randomValuation` is a faithful probability valuation on
the nontrivial quotient. `randomExpectation_eq` identifies the transported signed
simple expectation with the original `expectation`; `random_simpleIntegral` gives
the nonnegative version. Use `randomExpectation_prefixPayoff` for finite rational
payoff tables, `randomExpectation_headsCount` for the expected number of heads,
and `randomExpectation_centered_flip` for a signed example.

## Uniform simple limits, including on the random quotient

Import `LocaleLean.Integration.Uniform`. For a probability valuation `μ`, use
`uniformIntegral μ F hF`, where `hF : UniformSimple F` supplies a sequence of
rational simple functions uniformly approximating `F` in the analytic order.
Here `LocaleLean.Integration.UniformlyApproximates` means that for every positive
rational error bound, the absolute difference is eventually below that constant.
It uses no spatial points; the older `CantorSpace.UniformlyApproximates` uses
ordinary values, with a conversion theorem in the continuous random interface.

- `tendsto_uniformIntegral` handles every analytic uniform simple approximation.
- `uniformIntegral_eq_simple` recovers the signed simple integral.
- `UniformSimple.pullback` transports the domain through any σ-frame map.
- `uniformIntegral_pullback` preserves the integral for measure-preserving maps
  between probability valuations.

Import `LocaleLean.Integration.RandomCantorContinuous` for
`CantorSpace.randomContinuousExpectation F`. This is the intrinsic uniform
integral of the transported quotient function. `randomContinuousExpectation_eq`
identifies it with `continuousExpectation F`, and
`randomContinuousExpectation_congr` shows that equality of quotient functions
suffices. `tendsto_quotient_simpleIntegrals` accepts arbitrary quotient simple
approximations, with no lifting hypothesis. Real linearity and certified prefix
payoff error bounds are also provided.

## Comparing the lower and uniform integrals

Import `LocaleLean.Integration.UniformLower`. If `μ` is a probability valuation,
`hF : UniformSimple F` and `h0 : C.AnLE' 0 F`, then
`lowerIntegral_eq_ofReal_uniformIntegral μ hF h0` gives
`lowerIntegral μ F = ENNReal.ofReal (uniformIntegral μ F hF)`.
The left side is finite by `lowerIntegral_ne_top_of_uniformSimple`.
For a measure-preserving map between probability valuations use
`lowerIntegral_pullback_of_uniformSimple`. No lifting of target minorants is needed.
In the Cantor example `CantorSpace.random_lowerIntegral_eq_continuousExpectation`
computes this integral directly from the original continuous expectation.

## A clopen indicator on the quotient and an open indicator on the source

Import `LocaleLean.Integration.FirstHeads` and open `CantorSpace`.
The quotient clopen `randomOddHeads` records an odd first-head toss, counting
from one. Use `randomOddHeads_probability` for the extended nonnegative value
and `randomOddHeads_expectation` for the real expectation of its indicator.
`randomOddHeads_no_lift` rules out a source clopen representative. This
illustrates why the comparison proof bounds all target minorants at once.
The general uniform integral still requires probability mass and an explicit
uniform simple approximation.

Import `LocaleLean.Integration.LayerCantor` for `oddBet_limit`, `oddBet_pullback`
and `oddBet_iSup`. The original open event has a lower-real indicator there,
and its finite approximations give the same expectation of 2/3.
