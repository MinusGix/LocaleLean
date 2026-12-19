# Pointfree Integration on σ-Locales — Roadmap

Use [FEATURE_TRACKER.md](FEATURE_TRACKER.md) for current feature ordering, dependencies,
and architectural decisions. This roadmap retains the mathematical background and
research directions; its older session estimates are historical.

**Status**: reviewed 2026-09-06 against the implementation. Arc B is implemented
through characteristic-function multiplication. Arc C now has finite rational
representations, ring closure, disjoint partition normalization, and coefficient
comparison on common refinements. Arc E now has a representation-independent
nonnegative simple integral, with additivity and nonnegative rational homogeneity.
Analytic order is characterized by coefficient inequalities on partition overlaps;
analytic nonnegativity and monotonicity of the simple integral are now proved.
Simple functions also form a sublattice of `AnC X`, with closure under positive
parts, negative parts, and absolute values.
Restricted simple integrals are implemented over arbitrary opens, with clopen
indicator identities, monotonicity in the region, and disjoint clopen additivity.
For nonnegative simple integrands, the indefinite integral is now a `SigmaValuation X`,
with continuity from below and countable additivity over disjoint opens.
The simple-density formula is proved, including restricted integrals and composition
of successive weightings.
Integrable signed simple functions now have a real-valued integral, with a partition
sum formula, additivity, negation/subtraction, and homogeneity for rational scalars.
The signed integral also respects the analytic order on integrable simple functions.
Absolute-value and difference estimates, and integrability under absolute-value
domination, are proved in `Integration/Estimates.lean` (tracker FIN-01).
Signed restriction is implemented in `Integration/SignedRestriction.lean` (FIN-02),
requiring integrability only on the integration region.
Cantor cylinder expectations are implemented in `Integration/Cantor.lean` (APP-01):
finite-coordinate cylinders have probability `2⁻¹ ^ card`, rational prefix payoffs
have the uniform-average expectation, and the expected head count is `n / 2`.
This applies the simple integral to the existing fair-coin valuation; APP-02
builds the continuous-function approximation theorem on this foundation.
ARCH-01 now selects uniform rational prefix approximation for continuous Cantor
functions, with an explicit ordinary/pointfree bridge and analytic-order error
bound. See the [decision](docs/decisions/CANTOR_APPROXIMATION.md) for the exact
statements and APP-02A–C proof route. APP-02A is implemented in
`Reals/Evaluation.lean` and `Integration/Evaluation.lean`: continuous-function
conversion, evaluation, analytic-order detection, and the Cantor table error
equivalence. APP-02B–C are proved in `Integration/CantorApproximation.lean`:
compactness gives uniform finite-prefix oscillation control, rational tables
approximate every continuous Cantor function, and evaluation transfers the result
to every pointfree function on Cantor opens. APP-04 is implemented in
`Integration/CantorExpectation.lean`: continuous expectation is the independent
limit of uniform simple approximations, agrees with the old integral on simples,
and is real linear, monotone, and continuous under uniform convergence. Uniform
table errors bound errors in the corresponding averages. The subsequent spatial
comparison and convergence results are recorded below.
GEN-01–02 are implemented in `Integration/Lower.lean`: the supremum over analytic
nonnegative simple minorants defines an `ℝ≥0∞`-valued lower integral for any
σ-frame and valuation. It is analytically monotone and agrees with the old
nonnegative simple integral without finiteness assumptions. Integrands outside
the nonnegative domain have an empty admissible family and hence value zero;
this is not a signed integral. APP-05 is proved in `Integration/CantorComparison.lean`,
which identifies it with continuous expectation and, more generally, with the
classical integral for any finite Borel measure on Cantor space.
GEN-03–05 are implemented for this spatial class in `Integration/CantorConvergence.lean`:
monotone convergence, nonnegative additivity, an indefinite valuation on opens,
Fatou, signed real-linear integration and dominated convergence. These transport
mathlib results through the proved comparison and require supplied continuous
limits. The [scope decision](docs/decisions/SPATIAL_CONVERGENCE.md) and tracker
retain general-locale convergence as GEN-03G–05G.

## Driving star

*Make locale theory powerful.* Pointfree integration is a central application
of σ-locale measure theory, extending Simpson (MRS) and unifying:

- The function-space arc (`Reals`, `C X`, Riesz identities — sessions 16–27).
- The measure-theoretic arc (`SigmaValuation`, `outerSub`, Theorem 1.1, `Ran(μ)`).

## Reference papers

- **Bernardes 2025** — `docs/p2517.pdf`. "Lebesgue integration on σ-locales II"
  (extending simple to general functions). Our primary template.
- **Bernardes 2024** — her earlier paper "Lebesgue integration on σ-locales I"
  (simple functions). Cited as [5] throughout `p2517.pdf`; we don't have the PDF.
  Integration of simple functions + basic theory; most of Bernardes' Section 2
  builds on it.
- **Banaschewski–Gutiérrez García–Picado 2012** — `docs/ExtendedRealFunctionPointfree.pdf`.
  The extended reals frame `𝔏(ℝ̄)`, function rings `F̄(L)`, `LSC(L)`, `USC(L)`,
  `C̄(L)`, and the almost-reals `D(L)`. Primary reference for Arc A below.
- **Simpson MRS** — `docs/mrs.pdf`. Our anchor for the measure side.

## Current assets

- `Reals = 𝔏(ℝ)`, Banaschewski–Mulvey presentation via `PresentedRel`.
- `C X := Reals →σ X` with `CommRing (C X)`.
- `AnC X` wrapper with `Lattice` via AnLE'.
- `C.posPart`, `C.negPart`, `C.abs`; Riesz identities landed.
- `AnLE'.add`, `AnLE'.neg`, `AnLE'.sub`; triangle inequality.
- `SigmaValuation α` (σ-valuation on a σ-frame, M1–M4).
- `SigmaSublocale α` (coframe of σ-congruences, `𝒞(L)^op`).
- `outerSub μ : SigmaValuation (SigmaSublocale L)` (Simpson Thm 1 for fitted L).
- `Ran(μ)` (random sublocales, Simpson §6).
- `Integration.Clopen X`: complemented elements with a bundled complement and
  Boolean algebra structure; dual equivalence and principal sublocale constructors.
- `Integration.Clopen.χ : Clopen X → C X`: characteristic functions, including
  top/bottom/complement, disjoint additivity, and product-intersection identities.

## Design commitments (settled in session-27 discussion)

### Generalize from the start (Q1 direction)

Work with an arbitrary σ-frame X as the function target, not specifically
`𝒞(L)`. "Clopen" becomes **complemented element of X**. The function-side
construction specializes to `𝒞(L)`; pairing it with the existing measure on
sublocales still requires the bridge described below (tracker ARCH-02).

Rationale: Lean makes generalization nearly free; we've consistently profited
from it throughout the `Reals` / `C X` arc. Committing to Bernardes' specific
target would force an op-wrapping arc we don't need.

### Orientation cheat sheet

- **Function target** X: σ-frame (so `C X := Reals →σ X` has its ring/lattice
  structure unchanged).
- **Measure** μ: `SigmaValuation X` — works because `SigmaValuation` is
  defined on any `SigmaCompleteLattice`, and σ-frame ⊆ σ-complete-lattice.
- **Clopen element** of X: element with a complement in the σ-frame.

Specializing to Bernardes:
- Take `X := (SigmaSublocale L)ᵒᵈ` (the σ-frame of congruences, = Bernardes'
  `𝒞(L)`). Our `SigmaSublocale L` is registered as `Order.Coframe`; its op is
  a `SigmaFrame`.
- The measure bridge to this X is still open: reversing the order reverses
  monotonicity and exchanges bottom/top and joins/meets. An existing
  `SigmaValuation (SigmaSublocale L)` cannot simply be reused on the dual.
- Clopen elements of `(SigmaSublocale L)ᵒᵈ` are exactly the complemented
  σ-sublocales of L.

The clopen dual equivalence is implemented; transporting valuations needs
its own construction and hypotheses.

### No new `SimpleFun` type — embed as predicate on `C X`

The entire simple-function-integral path lives within `C X`:

```
χ : {x : X // IsComplemented x} → C X       -- characteristic function hom
IsSimple : C X → Prop                        -- predicate: f = Σ rᵢ · χ_Sᵢ
simpleIntegral : SigmaValuation X → (f : C X) → IsNonnegSimple f → ℝ≥0∞
∫_nonneg : C X → SigmaValuation X → ℝ≥0∞     -- sup over simple below
∫ : C X → SigmaValuation X → EReal           -- general, via posPart/negPart
```

Lemmas like `∫(f + g) = ∫f + ∫g` on simples become theorems about `C X` with
the `IsNonnegSimple` hypothesis, not theorems about a separate type. Uses our
existing ring-lattice machinery directly; no transfer work.

### Suggested file structure

New folder `LocaleLean/Integration/`:
- `Clopen.lean` — Arc B: `IsComplemented`, `complement`, lemmas. Boolean
  algebra structure on complemented elements.
- `Characteristic.lean` — the `χ` σ-frame hom + its ring-identities.
- `Simple.lean` — the `IsSimple` predicate + canonical-form normalization.
- `Integral.lean` — integral operator (simple / nonneg / general).
- Later: `MCT.lean`, `Fatou.lean`, `Additivity.lean` (once Arcs A, D land).

## Arc breakdown

### Arc A — Extended reals `𝔏(ℝ̄) = ExtendedReals`

Scope: build the Banaschewski–Gutiérrez García–Picado frame of extended reals,
parallel to our `Reals` but including ±∞.

- [ ] **`ExtendedReals.lean`** — `PresentedRel`-based construction. BGP12
  generators `(p, −)` and `(−, q)` for `p, q ∈ ℚ`, relations r1–r6:
  - r1. `(r, −) ∧ (−, s) = 0` when `r ≥ s`.
  - r2. `(r, −) ∨ (−, s) = 1` when `r < s`.
  - r3. `(r, −) = ⋁_{s>r} (s, −)` (interpolation from above).
  - r4. `(−, r) = ⋁_{s<r} (−, s)` (interpolation from below).
  - r5. `⋁_{r∈ℚ} (r, −) = 1` (we'd drop this for `𝔏(ℝ̄)`).
  - r6. `⋁_{r∈ℚ} (−, r) = 1` (ditto).
  The extended variant drops r5, r6; `𝔏(ℝ̄)` is `𝔏[p, q]` for any `p < q`
  (BGP12 Remark 2).
- [ ] **Bridge `Reals ↪σ ExtendedReals`** — σ-frame embedding; `ExtendedReals ↠ Reals`
  via `σ-sup-of-everything`. Natural embedding factoring through `C̄(L) ⊇ C(L)`.
- [ ] **Ring structure on `C̄ X := ExtendedReals →σ X`**: by BGP12, addition and
  multiplication are only **partial**. Full ring structure needs X to be
  extremally disconnected (or we use a "sum-compatible" predicate).
  Probably defer full ring wiring; define partial operations on compatible pairs.
- [ ] **Max/min, neg on `C̄ X`**: should be total (lattice operations).
- [ ] **Absolute value, posPart, negPart for extended functions.**
- [ ] **Almost-reals `D(L)`**: BGP12 Section 6. A sublattice of `C̄(L)` where the
  "domain of reality" is dense. For extremally disconnected L, operations are
  total and `D(L)` is an order-complete archimedean f-ring. *Interesting open
  direction*: are our σ-frames enough? Do we need to restrict to extremally
  disconnected ones for full additivity?

**Estimated effort**: 4–6 sessions. Parallel to our `Reals` arc but with
extended-real complications (±∞ edge cases throughout R1–R4 analogs).

### Arc B — Clopen / complemented σ-sublocales

Scope: complemented elements and their characteristic functions, generalized to X.

- [x] **`Integration.Clopen X`** — bundles `elt`, its `compl`, and an `IsCompl`
  witness in a bounded lattice. No separate `IsClopen` predicate is needed.
- [x] **Boolean algebra and uniqueness** — `Clopen.ext`, top/bottom, finite
  joins/meets, complement, and `Clopen.dualEquiv`.
- [x] **Principal sublocales** — `Clopen.ofClosedSub`, `Clopen.ofOpenSub`,
  `χClosedSub`, and `χOpenSub` in `Integration/ClopenSublocale.lean`.
- [x] **Characteristic function** — `Clopen.χ : Clopen X → (Reals →σ X)`
  in `Integration/Characteristic.lean`, with generator formula
  `(if p < 1 ∧ 1 < q then S.elt else ⊥) ⊔
   (if p < 0 ∧ 0 < q then S.compl else ⊥)`.
- [x] **Characteristic algebra** — `χ_top`, `χ_bot`, `χ_compl_gen`,
  `χ_sup_of_disjoint`, and `χ_inf` (product-intersection).

### Arc C — Simple functions

Scope: finite rational linear combinations of characteristic functions, using
an `IsSimple : C X → Prop` predicate as settled above.

- [x] **`IsSimple`** — finite rational characteristic-function representations
  in `Integration/Simple.lean`. `SimpleRep` is auxiliary list data, with evaluation
  into `C X`; `IsSimple.induction_on` supports proofs about represented functions.
- [x] **Domain splitting** — `Clopen.χ_split`, `SimpleRep.eval_split`, and
  `eval_refineAlong`: splitting along finitely many clopens preserves evaluation.
  `eval_eq_of_perm` also handles reordering terms.
- [x] **Disjoint partition normalization** — `SimpleRep.normalize` in
  `Integration/Partition.lean` returns pairwise disjoint, nonempty clopens covering
  `⊤`, preserves evaluation, and has no repeated domains. Zero coefficients are
  retained. `IsSimple.exists_partition` gives this representation for every simple
  function. The output is not canonically ordered or grouped by equal coefficient.
- [x] **Common refinements and coefficient equality** — `Integration/CommonRefinement.lean`
  gives `commonLeft`/`commonRight`, with the same nonempty disjoint domains and
  unchanged evaluations. `IsSimple.exists_common_partition` applies to any two
  simple functions. `eval_eq_iff_coeff_eq_on_overlaps` characterizes equality by
  coefficient agreement on nonempty overlaps; `common_eq_of_eval_eq` makes the two
  refined representations literally equal when their functions agree. The proof
  uses multiplication by cell indicators and requires no points of the locale.
- [x] **Representation-independent valuation sum** — `Integration/Integral.lean`
  proves finite additivity on disjoint clopens, invariance of `weightedSum` under
  common refinement, and `weightedSum_eq_of_eval_eq` for partition representations.
- [x] **Ring closure** — zero/one, rational constants, addition, negation,
  subtraction, multiplication, rational scaling, and finite sums; packaged as
  `simpleSubring X`. Multiplication uses pairwise intersections of domains.
- [x] **Lattice closure** — `Integration/Lattice.lean` proves that `refineWith`
  with coefficientwise min/max evaluates to analytic min/max. `IsSimple.min` and
  `IsSimple.max` give closure, bundled as `simpleSublattice X : Sublattice (AnC X)`.
  Nonnegative simple functions are closed under both operations. Positive parts,
  negative parts (`max (-f) 0`), and absolute values of arbitrary simple functions
  are nonnegative simple functions and therefore admit the existing simple integral.
- [x] **Nonnegative simple integral** — `IsNonnegSimple` asserts existence of a
  nonnegative rational partition representation; `simpleIntegral` sums coefficients
  times valuation in `ℝ≥0∞`. Computation works with any nonnegative expression,
  including overlapping domains. Addition and nonnegative rational scaling are proved.
- [x] **Analytic order and nonnegativity bridge** — `Integration/Order.lean`
  proves `eval_anLE_iff_coeff_le_on_overlaps` by restricting to open sublocales
  of partition cells. `isNonnegSimple_iff` identifies `IsNonnegSimple f` with
  `IsSimple f ∧ C.AnLE' 0 f`. Empty cells impose no coefficient constraint.
  Signed integration still requires a separate treatment of positive/negative parts.

### Arc D — Countable sup of functions

Scope: increasing-sequence sup on `C X` / `C̄ X`.

- [ ] **Function supremum construction** — choose a class of sequences and a
  function target for which analytic suprema exist (tracker ARCH-03). The earlier
  candidate `(σSup f) U := σSup_n (f n U)` is not valid in general: pointwise joins
  of inverse-image values need not be frame homomorphisms or analytic suprema.
  Use a justified ray-based or other limit construction with explicit hypotheses.
- [ ] **Monotone limit**: when `(fₙ)` is AnLE'-increasing, `σSup` is the
  supremum in the AnLE'-lattice `AnC X`.
- [ ] **Bernardes-style limit** (Lemma 6.1 p2517.pdf): for `(fₙ)` extended-real
  with complementation condition on `⋁_n fₙ(p, −)`, `sup fₙ` exists in `F̄(L)`.
  This is where extended reals become essential: the sup may involve +∞.
- [ ] **Limit inf, limsup** analogs — for Fatou's Lemma.

**Estimated effort**: 2 sessions. Depends on Arc A for the extended-real
version.

### Arc E — Integral operator

Scope: the actual `∫ · dμ` construction.

- [x] **Integral of nonneg simple functions over the whole target**:
  `simpleIntegral μ f hf`, well-defined by common refinement, with values in `ℝ≥0∞`.
  Indicator and rational constant formulas hold without a finite-measure assumption.
- [x] **Restricted simple integral over opens** — `Integration/Restriction.lean`
  defines `simpleIntegralOn μ U f hf` using `μ.restrict U`. The computation rule
  is `Σᵢ rᵢ · μ(U ⊓ Sᵢ)`, also for overlapping nonnegative expressions.
  Function additivity/scaling, monotonicity in the function and region, and
  intersection of successive restrictions are proved. For clopen regions,
  disjoint unions add and a region plus its complement recovers the whole integral.
- [ ] **Integral of nonneg functions** (Bernardes Def 2.2):
  `∫_S f dμ := sup { ∫_S g dμ | g simple, 0 ≤ g ≤ f }`.
- [ ] **Integral of general functions** (Bernardes Def 2.3):
  `∫_S f dμ := ∫_S f⁺ dμ - ∫_S f⁻ dμ` when at least one is finite. Uses our
  `posPart`/`negPart` identities directly.
- [x] **Integrable signed simple functions** — `Integration/Signed.lean` defines
  `SimpleIntegrable μ f` by finiteness of the absolute-value integral and
  `signedSimpleIntegral μ f hf` as the difference of the finite positive and
  negative integrals. It computes as `Σᵢ qᵢ * (μ Sᵢ).toReal` on any disjoint
  partition representation. Integrability is equivalent to finite measure of
  every cell with nonzero coefficient; zero coefficients may occur on infinite
  cells. All simple functions are integrable under finite valuations.
  Integrability is closed under addition, negation, subtraction, and rational
  scaling; the signed integral respects these operations and agrees with the
  nonnegative integral when finite. `signedSimpleIntegral_mono` proves analytic-order
  monotonicity via positivity of the difference; nonnegative/nonpositive integral
  lemmas are also available. This does not yet define signed integration
  for nonsimple functions or extended-valued signed integrals.
- [x] **Finite integral estimates and domination** — `Integration/Estimates.lean`
  proves integrability of absolute values, `|∫ f| ≤ ∫ |f|`, and the corresponding
  estimate for differences. A simple function satisfying `|f| ≤ |g|` is integrable
  whenever `g` is integrable, and its signed integral is bounded in absolute value
  by the absolute-value integral of `g`. All comparisons use the analytic order.
- [x] **Signed restriction** — `SimpleIntegrable.restrict` preserves integrability
  under valuation restriction. `signedSimpleIntegralOn` requires integrability
  only on the region and has a partition formula, rational linearity, monotonicity
  in the integrand, and an absolute-value estimate. For clopens, the indicator
  product is globally integrable whenever the original function is integrable
  on the region, and its signed integral equals the restricted integral.
  A clopen and its complement split the integral of a globally integrable function.
- [ ] **`Integrable`, `Summable`** predicates.
  The simple-function predicate `SimpleIntegrable` is implemented.

**Estimated effort**: 2–3 sessions. Core definitions plus well-definedness.

### Arc F — Integration theorems

Scope: the substantive content.

- [ ] **Prop 4.1 (scalar)** — `∫ λf dμ = λ · ∫ f dμ`. Easy.
  Nonnegative rational scaling is implemented for nonnegative simple functions.
  Arbitrary rational scaling is implemented for integrable signed simple functions.
- [ ] **Prop 4.2 (char restriction)** — `∫_S f dμ = ∫ f · χ_{S^c} dμ`. Key
  structural result; requires complemented S.
  Our open-region convention is implemented as `simpleIntegralOn_eq_mul_char`:
  `simpleIntegralOn μ S.elt f hf = simpleIntegral μ (f * S.χ) _`.
  Matching the paper's sublocale/complement convention still requires the measure bridge.
- [ ] **Prop 4.3 (monotone)** — `f ≤ g → ∫ f ≤ ∫ g`.
  Implemented for nonnegative simple functions as `simpleIntegral_mono`.
  Implemented for integrable signed simple functions as `signedSimpleIntegral_mono`.
- [ ] **Prop 4.4 (conditional monotonicity)** — `f ≤ g` may not be necessary;
  sufficient condition involving "sum-compatibility". *This is the non-trivial
  generalization Bernardes' framework permits.*
- [ ] **Thm 5.4 (indefinite integral is a measure)** — `η(S) := ∫_S f dμ`
  satisfies M1–M4 on `S(L)` for nonneg integrable f.
  The nonnegative simple case on our σ-frame target `X` is implemented in
  `Integration/Indefinite.lean` as `simpleIntegralValuation μ f hf`, with no
  finiteness assumption. Modularity and σ-continuity pass through the finite
  weighted sum. The existing valuation API supplies countable additivity over
  disjoint opens. Indicators recover restricted valuations; total mass is `∫ f dμ`,
  giving finite/probability valuation criteria. General integrands and the
  sublocale measure bridge remain open.
- [x] **Simple-density formula** — `Integration/Density.lean` proves
  `simpleIntegral_density` and `simpleIntegralOn_density` for nonnegative simple
  functions, with no finiteness assumption. `simpleIntegralValuation_density`
  identifies successive weightings with weighting by the product; their order
  therefore does not matter. `IsNonnegSimple.mul` supplies product closure.
- [ ] **Thm 6.3 (MCT)** — `lim ∫ fₙ dμ = ∫ lim fₙ dμ` for increasing (fₙ) under
  complementation condition. Needs Arcs A and D.
- [ ] **Thm 7.x (Fatou's Lemma)** — `∫ liminf fₙ dμ ≤ liminf ∫ fₙ dμ`.
- [ ] **Thm 8.x (conditional additivity)** — `∫ (f + g) dμ = ∫ f dμ + ∫ g dμ`
  under *sum-compatibility* of f, g. **The pointfree non-additivity phenomenon
  lives here — see open questions below.**
- [ ] **Thm 9.x (classical extension)** — `(λ^n)°` extends the classical
  Lebesgue integral (Bernardes Section 9). Unlocked once we have the σ-valuation
  on `S(ℝⁿ)` via `outerSub`.

**Estimated effort**: 4–6 sessions.

---

## Dependency graph

```
Arc A (Extended reals) ─┬──────────────────┐
                        │                  │
Arc D (σSup functions) ─┤                  │
                        │                  │
Arc B (Clopen sublocales) ── Arc C (Simple functions)
                        │                  │
                        ▼                  ▼
                      Arc E (Integral operator)
                        │
                        ▼
                      Arc F (Integration theorems)
                        │
                        ├── Thms 4.1–4.4, 5.4 (A/D not needed)
                        ├── Thms 6.x, 7.x (needs A, D)
                        └── Thms 8.x, 9.x (advanced)
```

**Critical path**: B → C → E → Thms 4.1, 5.4 (all without A or D). Gets us
the "indefinite integral is a measure" result without extended reals. That's
the *first real payoff*.

---

## Open questions and potential extensions

### Q1 — Can we generalize the target?

Bernardes works exclusively with target `𝒞(L)` (congruence frame of some
σ-frame L). Our `C X` framework handles arbitrary σ-frame X. Does integration
theory generalize?

Natural class: **σ-frames with enough complemented elements**. A σ-frame X has
"enough complements" if every element is a σ-join of complemented ones, or
similar. `𝒞(L)` trivially qualifies because its complemented elements are the
clopen congruences and they generate the frame.

Potential payoff: integration theory applicable to arbitrary σ-frames with
this property, not just `𝒞(L)`. May unify our `C X` Riesz work (arbitrary X)
with Bernardes' integration (X = 𝒞(L)).

**Status**: unexplored. Worth investigating once basic integration lands.

### Q2 — Can we extend beyond complemented σ-sublocales?

Bernardes restricts to complemented σ-sublocales for clean theorems (p. 3).
Her companion paper [6] addresses the general case with more technicalities.

Pointfree options:
- Use pullback sublocales (Simpson Prop 3.11) to reduce to the complemented
  case.
- "Soft" characteristic functions via approximation from clopen sublocales
  (which exist abundantly).
- The density / fittedness hypotheses already in our toolkit may suffice.

**Status**: depends on reading [6]. Relevant to Simpson Theorem 1.1 (μ* is a
σ-valuation on S(X) for fitted X) — fittedness is our entry point for
non-clopen cases.

### Q3 — Constructivity

Bernardes uses classical logic explicitly (p. 2). Our general preference is
constructive.

Issues to resolve:
- `ℝ≥0∞` uses classical `ℝ` from Mathlib. Constructive would need Dedekind
  reals + constructive infinity.
- Countable choice / dependent choice likely needed for MCT / Fatou.
- σ-continuity axioms of measure may interact with choice principles.
- The `sup {∫g dμ | g ≤ f}` in the nonneg integral definition uses classical
  sup on `[0, ∞]`.

Possible middle-ground: mark explicit classical dependencies, keep as much
constructive as possible. Our `Reals` and lattice-ring structure on `C X` are
already fully constructive; integration-specific classical axioms can be
isolated.

**Status**: open design question. Most likely ZF+DC as Bernardes does, but
worth marking axiom use at each theorem for a future constructivization pass.

### Q4 — The non-additivity phenomenon

Classically, `∫(f + g) = ∫f + ∫g` always (for integrable f, g). Pointfreely,
this *fails* in general (Bernardes Section 8). The paper gives sufficient
conditions via "sum-compatibility" (g and −f sum-compatible + a support
condition).

**Probability-theoretic framing** (due to user, 2026-04-18): think of this
as the pointfree analog of
```
P(A ∪ B) = P(A) + P(B) - P(A ∩ B).
```
The defect `P(A ∩ B)` classically vanishes when A, B are "disjoint enough".
Pointfreely, we may not have the tools to see that `A ∩ B` is "nothing" even
when classically it is — the σ-sublocale meet isn't Boolean in general, and
carries non-trivial structure that flat set-theory flattens out.

More concretely: for simple functions of clopens the identity
`1_A + 1_B = 1_{A ∪ B} + 1_{A ∩ B}` gives
`∫(1_A + 1_B) = μ(A ∪ B) + μ(A ∩ B) = μ(A) + μ(B)` via modularity (M3). So
**additivity holds on simple-function pairs**, exactly because `ClopenSub L`
is a Boolean algebra and inclusion-exclusion in `𝒞(L)` matches the classical
formula.

Non-additivity appears via the **sup extension to nonneg functions**:
`∫ f dμ := sup { ∫g dμ | g simple, 0 ≤ g ≤ f }`. Sup of sums vs. sum of sups
— `sup(f + g) ≤ sup f + sup g` always, with equality when sups are achieved
simultaneously. Classically, measurability guarantees alignable monotone
approximations. Pointfreely, the alignment may fail: approximating simple
functions for `f` and for `g` may have incompatible "support structures"
(non-clopen refinements, density mismatches), and their sum is bounded by a
finer simple function than either factor alone. Hence `∫(f + g) ≤ ∫f + ∫g`
in general, with strict inequality possible.

Separately, **extended-real edge cases**: `(+∞) + (-∞)` is undefined, hence
sum-compatibility. This is an orthogonal source of failure from the
structural one above.

**Open questions**:
- **Tight characterization** of when additivity holds/fails. Sum-compatibility
  is sufficient but probably not necessary. Is there a *maximal* class of
  pairs `(f, g)` with `∫(f + g) = ∫f + ∫g`?
- **Defect measure**: define `δ(f, g) := ∫f + ∫g - ∫(f + g) ≥ 0`. Is `δ`
  a bilinear form? Continuous in `(f, g)`? Vanishes under what conditions?
  Can we interpret `δ` as measuring "pointfree overlap between supports of
  f and g that classical measure can't see"?
- **Comparison with `add_max_min` — the "no-ghost vs. ghost" divide**:
  throughout the function-space arc (sessions 16–27) we've consistently
  proved *no-ghost* identities — `add_max_min`, Riesz posPart/negPart,
  triangle inequality, `add_neg_eq_ofReal_zero`, `mul_ofReal_zero`, etc. All
  succeed pointfreely on the nose as σ-frame-hom equalities. Integration
  non-additivity is the first genuine *ghost*: pointfree sees something
  classical doesn't, so classical equality becomes pointfree inequality.

  **Structural hypothesis**: no-ghost results are preservation identities at
  the σ-frame-hom level (e.g., `add_max_min` reduces to
  `(Tensor.lift maxHom minHom).comp addHom = addHom`, a hom equality in
  `Reals →σ Reals ⊗σ Reals`). Integration additivity requires transporting
  such identities through `μ : X → ℝ≥0∞`, which is *not injective*. The
  defect
  ```
  δ(f, g) := ∫f dμ + ∫g dμ − ∫(f + g) dμ ≥ 0
  ```
  is then a measure of what μ collapses — structural "overlap information"
  visible pointfreely but mapped to 0 in `ℝ≥0∞`, reappearing as missing mass
  when the rearrangement is performed classically. Heuristically, δ is a
  *cokernel*-like invariant of the pair `(μ, (f, g))`.

  If this framing is correct, it predicts: no-ghost identities hold in any
  `C X` for any σ-frame X (true for all our results so far), while
  integration-level identities require additional structure on μ to be
  injective / structure-preserving — precisely what "sum-compatibility" and
  related conditions are encoding.
- **Alternative integration theories**? Could a *different* notion of integral
  (e.g., a "congruence-resolved" integral that tracks the clopen-decomposition
  explicitly rather than collapsing to `ℝ≥0∞`) be always additive? Trade-off:
  finer invariant ↔ harder to compute. Unclear whether this is a reasonable
  research direction or a distraction.
- **Connection to Riesz-space integration theory**: in classical Riesz
  (vector-lattice) theory, integrals on an ordered vector lattice can be
  non-additive on non-comparable pairs. Pointfree = Riesz-space of `C X`-valued
  opens + weirdness of the coframe meet. Literature may have handled a version
  of this.

**Status**: philosophical + technical. Bernardes' sufficient conditions are
the starting point; extensions, characterizations, and the defect-measure
theory are open research. The probability-theoretic framing is a useful
anchor for building intuition.

### Q5 — Product valuations, Tonelli and signed Fubini

The nonnegative case is proved. [Product.lean](LocaleLean/Integration/Product.lean)
constructs the unique σ-valuation on the tensor with product rectangle
masses. [Tonelli.lean](LocaleLean/Integration/Tonelli.lean) integrates out one
factor of any nonnegative lower function and identifies both iterated
integrals with the product integral. The proof uses neither points nor
σ-finiteness. See [the construction](docs/LOWER_REALS.md#two-independent-coin-streams).

[Signed Fubini](LocaleLean/Integration/Fubini.lean) holds for integrable
differences of lower functions. [FubiniContinuous](LocaleLean/Integration/FubiniContinuous.lean)
specializes this to two-sided functions with finite absolute integral.
Exceptional sections form an outer-null sublocale. For finite valuations
on fitted σ-frames, passage to the random quotient preserves the integral
and identifies equivalent representatives by equality of cross sums.

[Continuous representatives](LocaleLean/Integration/Representative.lean)
on the finite fitted random quotient are unique when they exist. Existence
is equivalent to finding an integrable pair in the class with separated cuts
on both parts. Integrability then gives a bounded open cover for each part.
[The two games](docs/LOWER_REALS.md#can-we-bound-the-average) show why
a general signed Fubini theorem returns a class. The first has a continuous
indicator as its average. In the second the average is unbounded on every
nonempty open despite a continuous input of finite absolute integral.

### Q6 — L^p spaces

[Pointfree L¹ and converse Fubini](docs/POINTFREE_L1.md) are proved.
The intrinsic signed space is Banach for every σ-valuation. For σ-frames
generated by clopens under countable joins it is the completion of the
integrable rational tables. A geometric auxiliary factor realizes every
class by a continuous game, to within any positive absolute cost tolerance.
The no-alarm prize shows that an optimal game need not exist.

[Conditional expectations](docs/MARTINGALES.md) are contractive projections
for finite observations and their increasing limits on finite valuations.
L¹-bounded martingales have an [almost sure limit](LocaleLean/Integration/AlmostSure.lean)
and stabilize outside one open of arbitrarily small mass. The divergence
sublocale is null. Convergence to this limit in L¹ is equivalent to uniform
integrability. Possible continuations include
comparison with classical Cantor L¹ and a pointfree L² completion.

### Which refinements support continuous conditional laws?

[Continuous conditioning](docs/CONTINUOUS_CONDITIONING.md) now has a
universal property for selected signed prices and a simultaneous law on
open events for a generating report filtration. The full refinement is
characterized by complements for the old opens.
[Iteration](docs/CONDITIONING_ITERATION.md) stabilizes after one full
round, while individual requests admit a strict infinite hierarchy.
For a finite Borel measure on fitted opens, the
[measure algebra comparison](docs/MEASURE_ALGEBRA.md) identifies the
full refinement with measurable events modulo null differences. The
random quotient is the fixed part of an interior operator on this algebra.
The [representation theorem](docs/INTERIOR_REPRESENTATION.md) characterizes
these operators intrinsically on a faithful finite Boolean algebra of
events, using closed pieces and fittedness of the open frame.
[Certified bets](docs/CERTIFIED_BETS.md) give an equivalent test using
only prices. A single certified price table recovers ordinary probability
by decreasing limits and determines the observation logic.
The [Dutch-book games](docs/DUTCH_BOOKS.md) separate ordinary price
coherence from the availability of hedges. Fitness is the adaptive
resale condition. Choosing the hedge early tests for an open complement.

### Which almost sure laws become exact?

[Positive witnesses and local deadlines](docs/ALMOST_SURE_LAWS.md) have
different answers. On a finite fitted base, one bounded observation gives
a common clopen cover with local convergence for countably many L¹-bounded
martingales. On random Cantor space any preselected countable list of
prices leaves a bounded example with dense null divergence, even when its
limiting bit is subsequently revealed.

[The local Cauchy criterion](docs/LOCAL_CONVERGENCE.md) gives continuous
limits from swing bounds at each precision. A bounded fair game has
empty divergence yet needs more than finitely many binary answers for
one cover to work at every precision.

[Coin frequencies](docs/COIN_FREQUENCIES.md) give another test.
Arbitrarily late successes hold on Ran. The strong law acquires local
deadlines after one extra display. The common random part of every
nondegenerate bias is dense, null and strictly larger than the smallest
dense sublocale.

### What survives inside probability zero?

[Nullity](docs/PROBABILITY_ZERO.md) on a finite faithful fitted base
is equivalent to the absence of any probability σ-valuation on the
sublocale itself. On the random fair-coin locale every sublocale is a
join of null ones. On a clopen-generated base under these hypotheses
a null region can be [isolated exactly](docs/EXACT_EXCEPTIONS.md) by
one bounded observation, a finite-cost game or summable clopen errors
precisely when it is $G_\delta$.

[Conditioning at zero](docs/CONDITIONING_AT_ZERO.md) compares limiting
prices with finite coherence inside a null region. The
[limit criterion](docs/LIMITING_PRICES.md) permits every ambient law
on the dense coin example and precisely the laws of copying in the
[matching experiment](docs/JOINT_RANDOMNESS.md). On the joint random
quotient for independence even the fixed matching-prefix prices admit
no limiting law. [Convergence on every clopen](docs/COUNTABLE_TESTS.md)
forces countably coherent prices on any clopen-generated σ-frame.
Agreement in the limit on any one prescribed countable family is weaker.
For further directions see the
[research questions](docs/RESEARCH_DIRECTIONS.md).

### Q7 — Radon–Nikodym

**Signed L¹ case proved for finite laws on fitted σ-frames.** For
valuations $\mu,\nu$, a unique signed class $x$ with
$\int_U x\,d\mu=\nu(U)$ for every open $U$ exists exactly when every
$\mu$-null sublocale is $\nu$-null. Equivalently,
$\operatorname{Ran}(\nu)\le\operatorname{Ran}(\mu)$. This requires no
filtration. If generating finite observations are available, uniform
integrability of the ratio tables tests the same condition. See the
[proof and hypotheses](docs/CHANGE_OF_LAW.md) and
[Lean theorem](LocaleLean/Integration/RadonNikodym.lean).

**Single lower density remains a different question.**
[ClosedDensity](LocaleLean/Integration/ClosedDensity.lean) settles closed
restrictions of a finite faithful valuation. A lower density exists
exactly when the removed open has an open complement. Even domination
on increments cannot guarantee this on random Cantor space. See the
[Hahn decomposition question](docs/SIGNED_GAMES.md)
and [Goubault-Larrecq's valuation theorem](https://arxiv.org/abs/2307.01788).
Another extension would treat σ-finite reference laws and local
integrability.

### Q8 — Connection to Dedekind σ-completeness of the function ring

BGP12 proves for extremally disconnected L, `D(L)` is an order-complete
archimedean f-ring with unit. This is classical "C-star algebra"-adjacent
structure. Our `C X` arc has built the algebraic/lattice scaffolding for the
finite case. An extension to `C̄ X` + extremal disconnectedness would give
the same result pointfreely.

**Status**: natural synthesis once Arc A lands.

---

## Realistic scoping

**First milestone (Arcs B, C, E-partial, F-partial)**: clopen sublocales +
characteristic functions + simple functions + simple-function integration +
Prop 4.1–4.4 + Thm 5.4 (indefinite integral is a measure).

Estimate: **5–7 sessions**. All without extended reals or countable sup on
functions. Delivers the "pointfree integration works on σ-locales" headline
result.

**Second milestone (Arc A full + Arc D + Thms 6.x, 7.x)**: extended reals +
function-sup + MCT + Fatou.

Estimate: **6–8 additional sessions**. Adds the convergence theorems; opens
up the classical Lebesgue side.

**Third milestone (Arc F-advanced + classical bridge)**: conditional
additivity + classical Lebesgue extension + integration over non-complemented
sublocales.

Estimate: **4–6 additional sessions**. Completes the Bernardes program and
lands the Simpson-style classical bridge (Remark 3.1: measures on all
subsets of ℝⁿ via `(λⁿ)°`).

**Fourth milestone (extensions)**: Fubini, L^p, Radon–Nikodym.

Estimate: **open-ended research**. Each is a substantial project.

---

## Immediate next step

Follow the recommended sequence in [FEATURE_TRACKER.md](FEATURE_TRACKER.md).
The tracker separates finite API work, approximation, the lower-integral definition,
function limits, and the sublocale measure bridge, and records alternative branches.
Update priorities there as the intended application and theorem hypotheses become clearer.
