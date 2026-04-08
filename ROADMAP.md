# LocaleLean Roadmap

Strategy: build on Mathlib's `Order.Frame`, `Nucleus`, `Sublocale`, `FrameHom` where possible.
Define new structures only when Mathlib's versions are insufficient (e.g. sigma-frames).

Items are ordered roughly by dependency. Each top-level item is a concept area;
sub-items are specific things to formalize, expanded as we tackle them.

---

## 1. Sigma-frames and sigma-locales

**DONE:**
- `SigmaCompleteLattice`: `σSup : (ℕ → α) → α` as primitive, with `σiSup` for `Encodable` types.
- `SigmaFrame`: σ-distributive law, derives `DistribLattice`, `OmegaCompletePartialOrder`.
- `SigmaFrameHom` (→σ): preserves ⊓, ⊤, ⊥, σSup. `SigmaFrameHomClass` typeclass.
- `FrameHomClass → SigmaFrameHomClass` bridge. `Frame → SigmaFrame` instance.

**OPEN:**
- Sigma-locale as opposite category (not needed yet for MRS).
- Strongly Lindelöf / countably based (Def 3.3, Prop 3.4).
- Relationship to frames: every strongly Lindelöf σ-locale is a locale.

## 2. Measures on lattices (MRS Section 2)

**Implementation plan (in `LocaleLean/Measure/`):**

```
SigmaValuation α  -- structure, the data
├── toFun : α → ℝ≥0∞
├── map_bot' : toFun ⊥ = 0
├── monotone' : Monotone toFun
├── modular' : ∀ x y, toFun x + toFun y = toFun (x ⊔ y) + toFun (x ⊓ y)
└── σcontinuous' : ∀ f, Monotone f → toFun (σSup f) = ⨆ i, toFun (f i)

IsFiniteValuation μ         -- class, μ(⊤) < ⊤
IsProbabilityValuation μ    -- class, μ(⊤) = 1
IsSigmaFiniteValuation μ    -- class, ∃ covering with finite values
```

**DONE:**
- `SigmaValuation` (Def 2.1): structure with FunLike, ext, basic API.
- `IsFiniteValuation` (`μ(⊤) ≠ ⊤`), `IsProbabilityValuation` (`μ(⊤) = 1`).
- Lemma 2.5 (`modular_sub`): monotone difference bound.
- Lemma 2.6 (`modular_sub_double`): double difference bound (stronger than Simpson's).
- Stable σ-continuity (Def 2.7, `StablySigmaContinuous`):
  Lemma 2.8 (σ-frames), Lemma 2.9 (finite), Lemma 2.10 (exhaustion criterion).
- Countable additivity (Prop 2.3, `countably_additive`): on σ-frames.
- Binary disjoint additivity (`map_sup_of_disjoint`), finite additivity via `partialSup`.
- Continuity (`IsContinuous`, Def 2.11) and cocontinuity (`IsCocontinuous`, Def 2.14):
  definitions for complete lattices. `IsCocontinuousOnFinite` for finite-measure filtered sets.

- Prop 2.13 (`CountableSubcoverProperty`): countable subcover ⟹ complete lattice +
  every measure continuous. `CompleteLattice` instance via `completeLatticeOfSup` pattern.
  Ascending sequence extraction via `DirectedOn.exists_ascending_dominating`.

**OPEN:**
- Prop 2.4: σ-complete boolean algebra ↔ countably additive (routine, deferred)

**Design notes:**
- σ-continuity stated for ascending (`Monotone`) families, not arbitrary σSup families.
  This is equivalent to stating it for `Chain α`; both are the same mathematical object.
- Monotonicity is NOT derivable from the other axioms (needed independently).
- Using Mathlib's `ENNReal` (`ℝ≥0∞ = WithTop ℝ≥0`) for the codomain.
- Truncated subtraction (`tsub`) in ENNReal requires care: only subtract when
  `e' ≤ e` and `e' < ∞` for meaningful results.

## 3. Open and closed sublocales (MRS Section 3, Def 3.8)

**DONE:**
- `openSub W` and `closedSub W` defined as σ-congruences.
- Complementarity (Prop 3.9.1): both join and meet directions proved.
- `openSub_mono`, `closedSub_anti` (order preservation/reversal).
- `openSub` preserves `⊔` (both dirs): `openSub (W₁ ⊔ W₂) ↔ openSub W₁ ⊔ openSub W₂`
- `closedSub` preserves `⊓` (both dirs): `closedSub (W₁ ⊓ W₂) ↔ closedSub W₁ ⊔ closedSub W₂`
- `openSub_inf_le_sup`: one direction for `⊓` (the other requires relational composition)
- `closedSub_sup_ge`: one direction for `⊔`
- Notation: `a ≡ b [σmod Y]` for congruence, `⋁σ f` for σSup.
- `openSub_top`, `openSub_bot` (both directions).

**Key insight (from ChatGPT research, verified):**
- `θ_{W₁} ∩ θ_{W₂} = θ_{W₁ ⊔ W₂}` — intersection of open congruences = congruence of **join**
- `θ_{W₁ ⊓ W₂} = θ_{W₁} ∘ θ_{W₂}` — congruence of **meet** = relational **composition**
- Counterexample in P({1,2}) shows the naïve `θ_{W₁ ⊓ W₂} = θ_{W₁} ∩ θ_{W₂}` fails.
- The exact condition for `θ_{W₁ ⊓ W₂} ⊆ θ_{W₁}` is simply `W₁ ≤ W₂`.

**DONE:**
- `openSub_inf`: `openSub (W₁ ⊓ W₂) = openSub W₁ ⊓ openSub W₂` (meet = relational composition)
- `closedSub_sup`: `closedSub (W₁ ⊔ W₂) = closedSub W₁ ⊓ closedSub W₂` (dual)

**OPEN:**
- ~~`openSub` preserves σSup (Prop 3.9.2): needs indexed ⊔ on `SigmaCongr`.~~ DONE
- ~~`openSub` / `closedSub` interaction with `⊓` / `⊔` via relational composition.~~ DONE
- ~~`closedSub` sends σSup to joins in S(X) (Prop 3.9.3): needs Inf on `SigmaCongr`.~~ DONE

## 4. Sublocale lattice structure (MRS Section 3)

**DONE:**
- **Coframe law (Prop 3.7)**: `Y ⊔ iInf Z = iInf (Y ⊔ Z ·)` — joins distribute over
  indexed meets in `S(X)`. Proved using the median/majority term for distributive lattices.

**DONE:**
- **Prop 3.10.1**: `openSub W ⊓ iSup Y = iSup (openSub W ⊓ Y ·)` — open sublocales
  distribute meets over indexed joins.
- **Prop 3.10.2**: `Y ⊓ openSub (σSup f) = iSup (Y ⊓ openSub (f ·))` — σ-sublocale
  meets distribute over countable open joins.
- Key lemma: `openSub_inf_rel` — `(openSub W ⊓ Y).rel a b ↔ Y.rel (a ⊓ W) (b ⊓ W)`.

**OPEN:**
- **Distributivity in S(X)**: open sublocales distribute over arbitrary sublocale meets:
  `U ∩ ⋁ᵢ Yᵢ = ⋁ᵢ (U ∩ Yᵢ)` for open `U` (Prop 3.10.1).
  Sigma-sublocale meets distribute over countable open joins (Prop 3.10.2).
- **Inverse image on sublocales**: for sigma-continuous `f : X → Y`,
  `f⁻¹ : S(Y) → S(X)` preserving arbitrary meets and finite joins (Prop 3.11).
- **Sublocales of sublocales** (Prop 3.12): `S(Y) ≅ {Z ∈ S(X) | Z ⊆ Y}`.

## 5. Separation properties and bases (MRS Section 3)

- **Base of a sigma-locale** (Def 3.3): subset `B ⊆ O(X)` such that every open is a countable join of basics.
- **Countably based**: has a countable base.
- **Strongly Lindelof** (Def 3.3.3): `O(X)` satisfies the countable subcover property.
- **Prop 3.4**: countably based ⟹ strongly Lindelof ⟹ locale. Sigma-continuous maps between
  strongly Lindelof locales are continuous.
- **Zero-dimensional** (Def 3.14): base of clopens.
- **Regular** (Def 3.14): every open is a countable join of opens `V` with a closed `C` such that `V ⊆ C ⊆ U`.
- **Fitted** (Def 4.3): every sublocale equals the meet of its open neighbourhoods. Equivalent to:
  every closed sublocale equals the meet of its open neighbourhoods. Implied by regularity.

**DONE:**
- `IsFitted α` (Def 4.3): universal property formulation — `Y` is the GLB of its open neighbourhoods.
- `isFitted_le_iff`, `isFitted_eq_iff`: characterization of ≤ and = via open neighbourhoods.
- `isFitted_iff_eq_sInf`: equivalent to Simpson's literal `Y = ⋂ N(Y)` via `CompleteLattice.sInf`.

## 6. Filters of opens and outer measure (MRS Section 5)

The technical heart of the paper.

**DONE:**
- `CompleteLattice` on `SigmaCongr` (arbitrary joins/meets via `GeneratedRelSet`).
  Compatibility: `iSup_eq_sSup`, `iInf_eq_sInf`, `sSup_pair`, `sInf_pair`.
- `OpenFilter α`: structure for filters on a σ-frame, with `Lattice`, `BoundedOrder`,
  and `CompleteLattice` instances. Ordering by reverse inclusion (⊇).
  Joins = intersections. Meets = filter generated (`FilterGen` inductive).
- `principalFilter U`: the principal filter `{V | U ≤ V}`, with `principalFilter_mono/sup/inf`.
- `neighFilter Y`: the neighbourhood filter `N(Y) = {U | Y ≤ openSub U}`, with `neighFilter_mono`,
  `neighFilter_openSub`, `neighFilter_top/bot`.
  Preserves joins: `neighFilter_sup`, `neighFilter_σSup`.
- `outerFilter μ F`: outer measure `μ°(F) = ⨅{μ(U) | F.mem U}` on filters.
- `outerSub μ Y`: outer measure `μ*(Y) = μ°(N(Y))` on sublocales.
  `outerSub_openSub`: μ* agrees with μ on opens. `outerSub_top/bot`.
- **Prop 5.2 (complete, sorry-free)**: μ° is a (co)continuous measure on Fil(O(X)).
  `outerFilter_bot`, `outerFilter_mono`, `outerFilter_modular`, `outerFilter_σcontinuous`.

**OPEN (in priority order):**
- (a) `SigmaValuation` instance for μ° on `OpenFilter` — package Prop 5.2 axioms.
- (b) **⋂ function**: `filterMeet F = sInf {openSub U | F.mem U}` mapping Fil → S(X).
- (c) **Adjunction N ⊣ ⋂** (Prop 5.6.1): `N(Y) ≥ F ↔ Y ≤ ⋂F`.
  N preserves joins (done), ⋂ preserves meets, ⋂ preserves finite joins.
- (d) **Prop 5.5 (measure-induced congruence r(F))**: the crux construction.
  Uses Lemmas 2.5-2.6. Shows r(F) ⊆ ⋂F and μ*(r(F)) = μ°(F).
- (e) **Prop 5.6.2**: `μ*(⋂F) = μ°(F)` for finite-measure F (from Prop 5.5 + fittedness).
- (f) **Theorem 1**: μ* is a measure on S(X) for fitted X.

## 7. Congruence from measure (MRS Section 5)

- **Measure-induced congruence** `=_{r(F)}` on `O(X)` for finite-measure filter `F` (Def after 5.3):
  `U =_{r(F)} V` iff for all `ε > 0`, exists finite-measure `W ∈ F` with
  `μ(W ∩ U) - μ(W ∩ U ∩ V) < ε` and symmetrically.
- **Lemma 5.4**: equivalent characterization via uniform bounds.
- **Prop 5.5**: `=_{r(F)}` is a congruence; `r(F) ⊆ ⋂F`; `μ*(r(F)) = μ°(F)`.
- This is the crux: constructing a sublocale from a filter whose outer measure matches.

## 8. Theorem 1: outer measure is a measure (MRS Section 5 + Theorem 1)

- On a **fitted** sigma-locale X with measure μ:
  1. `μ*` is a measure on `S(X)`.
  2. `μ*` is cocontinuous on finite-measure filtered subsets of `S(X)`.
  3. If μ is sigma-finite, then `μ*` is stably sigma-continuous.
- Proof uses the filter machinery (Sections 6-7 above) and the fittedness assumption
  to transfer measure properties from `Fil(O(X))` to `S(X)`.

## 9. Random sigma-sublocales (MRS Section 6)

The main payoff.

- **Theorem 2**: for finite measure `μ(X) = M`, the set `{Y ∈ S(X) | μ*(Y) = M}` is a filter,
  and its meet `Ran(μ)` is the smallest sigma-sublocale of measure M.
  `Ran(μ) = ⋂{W open | μ(W) = M}`.
- **Congruence characterization** (Prop 6.1): `U =_{Ran(μ)} V ⟺ μ(U) = μ(U ∩ V) = μ(V)`.
- **Prop 6.2**: `U =_{Ran(μ)} V` iff `μ*((U ∪ V) ∩ (U ∩ V)ᶜ) = 0` (null symmetric difference).
- **Prop 6.3**: `Ran(μ) = X` iff μ is faithful (`U ⊆ V, μ(U) = μ(V) ⟹ U = V`).
- **Def 6.4**: X is **random** if `Ran(μ) = X`.
- **Example 6.5**: the locale of random sequences `Ran` — smallest measure-1 sublocale of `2^ω`
  under uniform probability. Pointless, countably based, zero-dimensional, random.
- **Corollary 1**: measure restricts to sublocales. `μ|_Y` on `O(Y)` and `μ*|_Y` on `S(Y)` are measures.

## 10. Constructivization (MRS Section 7, future work)

Simpson notes the paper is classical (ZF+DC) and flags constructivization as future work.
Key issues:
- Weights on opens may not be Dedekind reals; need generalized reals approximated from below by rationals.
- Extending to sublocale lattice needs even more complex real number notion.
- Our formalization preference for constructivity may require addressing these from the start.
