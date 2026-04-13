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
- ~~`openSub` preserves σSup (Prop 3.9.2): needs indexed ⊔ on `SigmaSublocale`.~~ DONE
- ~~`openSub` / `closedSub` interaction with `⊓` / `⊔` via relational composition.~~ DONE
- ~~`closedSub` sends σSup to joins in S(X) (Prop 3.9.3): needs Inf on `SigmaSublocale`.~~ DONE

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
- ~~**Sublocales of sublocales** (Prop 3.12): `S(Y) ≅ {Z ∈ S(X) | Z ⊆ Y}`.~~ DONE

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

**DONE (in `Regularity.lean`, sorry-free):**
- `closedSub_le_openSub_iff`: `closedSub W ≤ openSub U ↔ U ⊔ W = ⊤`.
- `closedSub_rel_implies_openSub_rel`: `V ⊓ C = ⊥ → closedSub V` implies `openSub C`.
- `WellInside V W`: frame-theoretic well-inside (∃ C, V ⊓ C = ⊥ ∧ W ⊔ C = ⊤).
- `exists_wellInside_of_mem`: regularity gives well-inside opens for each point.
- `closedSub_eq_sInf_openNeighbours` (**Condition 2**, Prop 4.2.2): every closed sublocale
  of a regular second-countable space equals the sInf of its open neighbourhoods.
- `closedSub_clopen_eq_openSub_compl`: for clopens, `closedSub V = openSub Vᶜ`.

**KNOWN FALSE (2026-04-12, removed from codebase):**
- `le_openSub_nucleus`: `C ≤ openSub(j(a))` was proposed as a route to fittedness
  but is **false in general**. Counterexample: `α = P({1,2})`, `C = openSub({1})`,
  `a = ∅`. Nucleus `j(∅) = {2}`, but `C ≤ openSub({2})` fails.

**OPEN (requires a different approach):**
- `isFitted_of_profinite` / `isFitted_of_regularSpace` / `isFitted_cantorSpace`:
  need a non-nucleus route. Likely Simpson's Prop 4.2 Condition 2 ⇒ 1 via
  sublocale decomposition, or direct spatial argument.

## 6. Filters of opens and outer measure (MRS Section 5)

The technical heart of the paper.

**DONE:**
- `CompleteLattice` on `SigmaSublocale` (arbitrary joins/meets via `GeneratedRelSet`).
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

**DONE:**
- `outerFilterValuation` — `SigmaValuation` instance for μ° on `OpenFilter` (Prop 5.2).
- `filterMeet F` — `sInf {openSub U | F.mem U}` mapping Fil → S(X).
- `neighFilterGC` — Galois connection N ⊣ ⋂ (Prop 5.6.1).
  N preserves all joins, ⋂ preserves all meets.
  `filterMeet_principalFilter`, `neighFilter_openSub_eq`, `filterMeet_inf`.
- `filterMeet_neighFilter` — fitted round-trip: `⋂(N(Y)) = Y` for fitted X.
- `filterMeet_sInf_neighFilter_le` — key inequality for cocontinuity transfer.
- `measureCongrRel` / `measureCongr` — Prop 5.5, measure-induced congruence r(F).
  Lemma 5.4 (both directions), r(F) ≤ ⋂F, μ*(r(F)) = μ°(F).
- `outerSub_filterMeet` — Prop 5.6.2: μ*(⋂F) = μ°(F). Does NOT need fittedness.
- `outerSubValuation` — **Theorem 1.1**: μ* is a σ-valuation on S(X) for fitted X.
  Only modularity needs fittedness; σ-continuity does not.
- `outerFilter_isCocontinuousOnFinite` — Prop 5.2 cocontinuity of μ° on filtered sets.
  Key lemma: `FilterGen_mem_of_directed`.
- `outerSub_isCocontinuousOnFinite` — **Theorem 1.2**: μ* is cocontinuous on
  finite-measure filtered subsets of S(X).

**OPEN:**
**DONE:**
- `outerSubValuation_stablySigmaContinuous` — **Theorem 1.3**: stable σ-continuity for σ-finite μ.
- `SigmaCompleteLattice` on `SigmaSublocale` derived from `CompleteLattice` (single instance).

## 7. Random sigma-sublocales (MRS Section 6)

**DONE** (in `Random.lean`):
- `fullMeasureSet` — filter properties: ⊤ ∈, upward closed, ⊓-closed, directed.
- `fullMeasureFilter` — F_M = {W | μ(W) = M} as `OpenFilter`.
- `ran` — `Ran(μ) = sInf {Y | μ*(Y) = M}`.
- `ran_measure` — **Theorem 2.1**: `μ*(Ran(μ)) = M`.
- `ran_le_openSub_iff` — **Corollary 2**: `Ran(μ) ≤ openSub W ↔ μ(W) = M`.
- `ran_eq_sInf_openSub` — characterization via full-measure opens.
- `ran_eq_measureCongr` — `Ran(μ) = r(F_M)`.
- `ran_rel_iff` — **Prop 6.1**: `U =_{Ran} V ↔ μ(U) = μ(U ⊓ V) = μ(V)`.
- `ran_eq_top_iff` — **Prop 6.3**: `Ran(μ) = ⊤ ↔ μ faithful`.
- `IsFaithful`, `IsRandom` — **Def 6.4**.

**DONE:**
- **Corollary 1**: `restrictedMeasure μ Y` — restricted measure μ|_Y on sublocale Y.
  Uses Prop 3.10.2, binary coframe distributivity (`sup_inf_left'`), `outerSub_modular/σcontinuous`.

**DONE:**
- **Prop 6.2**: `ran_rel_iff_null_symm_diff` — `U =_{Ran} V ↔ μ*(openSub(U⊔V) ⊓ closedSub(U⊓V)) = 0`.
  Key lemma: `outerSub_openSub_inf_closedSub` decomposes μ(U⊔V) = μ(U⊓V) + μ*(symm diff).

**DONE:**
- **Example 6.5**: The locale of random sequences on Cantor space `2^ω = (ℕ → Bool)`.

  1. `CantorSpace.lean` — σ-frame and measure (sorry-free):
     - `SigmaValuation.ofMeasure`: bridges `Measure α → SigmaValuation (Opens α)` for Borel spaces
     - `fairCoin`: uniform probability measure on `Bool` via `uniformOn Set.univ`
     - `cantorMeasure`: `Measure.infinitePi (fun _ => fairCoin)` on `ℕ → Bool`
     - `cantorValuation`: `ofMeasure cantorMeasure`, with `IsProbabilityValuation`
     - `cantorMeasure_singleton`: `cantorMeasure {x} = 0` for all `x : ℕ → Bool`
       (via `infinitePi_singleton` and `∏' i, 1/2 = 0`)

  2. `CantorRandom.lean` — Ran(λ) and pointlessness (sorry-free, **no fittedness needed**):
     - `PointLivesIn x Y`: spatial point `x` respects congruence `Y`
     - `cantorValuation_openCompl`: `cantorValuation ({x}ᶜ) = 1`
     - `openSub_openCompl_mem_fullMeasureSet`: `openSub({x}ᶜ)` has full measure
     - `ran_rel_top_openCompl`: `Ran(λ)` identifies `⊤` with `{x}ᶜ`
       (via `sInf_le` + `outerSub_openSub`, bypassing `ran_rel_iff`)
     - `ran_has_no_points`: no `x : ℕ → Bool` lives in `Ran(cantorValuation)`

  **Key insight**: The pointlessness proof does NOT require fittedness (`IsFitted`).
  Instead of using `ran_rel_iff` (which needs fittedness), we go directly through
  `sInf_le`: since `openSub({x}ᶜ)` is full-measure, `ran ≤ openSub({x}ᶜ)`, and
  `openSub({x}ᶜ)` trivially identifies `⊤` with `{x}ᶜ`.

## 8. Remaining infrastructure (MRS Sections 3-4)

**DONE:**
- **Prop 3.12**: `S(Y) ≅ {Z ∈ S(X) | Z ≤ Y}` — sublocales of sublocales.
  Relative opens, down-set closure, fittedness characterization, Corollary 1.

**IN PROGRESS:**
- **Prop 3.11**: Pullback `f⁻¹ : S(Y) → S(X)` for σ-continuous `f : X → Y`.
  Done: definition (`PullbackRel` inductive), `pullback_openSub` (Prop 3.11.1),
  monotonicity, ⊤/⊥ preservation, `pullback_sInf` (Prop 3.11.3, sorry-free).
  Principal congruences: `principalCongr`, `pullback_principalCongr`, `eq_sInf_principalCongr`.
  **1 sorry**: `pullbackRel_median` base case (hard direction of `⊔`-preservation).

  **The `pullback_sup` problem (detailed analysis, 2026-04-09):**

  The hard direction is: `pullback f Z₁ ⊔ pullback f Z₂ ≤ pullback f (Z₁ ⊔ Z₂)`.
  Equivalently: if both pullback congruences identify `a` with `b`, so does the
  pullback of their intersection.

  The Jónsson median approach (mirroring `generatedRelSet_median` for the coframe law)
  works for all inductive cases except the **base case**: given `Z₁.rel U V` and
  `PullbackRel f Z₂ x y`, show `PullbackRel f (Z₁ ⊔ Z₂) (median x (f U) y) (median x (f V) y)`.
  The obstruction is that `x, y ∈ α` are arbitrary (not necessarily `f`-images), so the
  median can't be lifted to β for `PullbackRel.base`. An inner induction on `PullbackRel f Z₂ x y`
  fails at the `trans` case because the outer median arguments shift.

  **Approaches investigated:**
  - **Principal congruence + sInf monotonicity**: sInf monotonicity goes the wrong direction.
  - **PIP (Principal Intersection Property)**: PIP ≤ is easy via median specialization, but
    PIP ≥ requires extracting `W.rel a b` from `W.rel (median a b c) (median a b d)`, which
    doesn't follow without Heyting implication.
  - **Johnstone (Stone Spaces)**: Requires Heyting implication for closed congruences.
  - **Manuell (docs/manuell_congruence_frames.pdf)**: Proves the congruence lattice of a
    κ-frame is itself a **frame** (Cor 2.52).

  **Correction (2026-04-11)**: Manuell's "frame" is in the **inclusion** ordering. Our
  `SigmaSublocale` uses the **reversed** ordering (finer = larger), so Manuell's result
  translates to `Order.Coframe (SigmaSublocale α)` — which we already proved as `sup_sInf`
  via the Jónsson median argument.

  `Order.Frame (SigmaSublocale α)` is in fact **false** in general. Counterexample: the
  ideal frame of `P(ω)` is a frame but not a coframe, so the dual ordering is not a frame.
  Manuell's result gives us `sdiff` (co-Heyting), not `himp` (Heyting).

  **Resolution: Fittedness + coframe law**

  - `Order.Coframe (SigmaSublocale α)` is now registered (SigmaSublocale.lean).
  - `pullback_sup_of_fitted` is proved (PullbackSublocale.lean): given `IsFitted β`,
    `pullback f (Z₁ ⊔ Z₂) = pullback f Z₁ ⊔ pullback f Z₂`. Uses the sInf characterization
    `pullback_eq_sInf_openSub_of_fitted` + the coframe law on `SigmaSublocale α`.
  - The **unconditional** `pullback_sup` sorry remains open: requires either proving
    fittedness holds for the relevant σ-frames, or a genuinely different approach.
  - `le_openSub_nucleus` as originally stated is **false**. Counterexample:
    `C = openSub({1})`, `a = ∅` on `P({1,2})`: nucleus `j(∅) = {2}`, but
    `C ≤ openSub({2})` fails (x = {1}, y = ∅ satisfy openSub({2}) but not C).
    The fittedness proof for regular spaces needs a different route (possibly via
    Simpson's Prop 4.2 Condition 3 → 1, or direct spatial decomposition).

**OPEN (in priority order for extensions):**
- **Fittedness for regular 2nd-countable spaces** (Simpson Prop 4.2, Condition 2 ⇒ 1):
  would unblock `pullback_sup_of_fitted` for the relevant cases, and
  `isFitted_cantorSpace`. Not via the nucleus approach (false as shown above).
- **Targeted Manuell formalization** (independently useful): Lemma 2.17 principal
  congruence = `closedSub b ⊔ openSub a`, Cor 2.18 structure theorem, dense
  congruences (§2.6) for Booleanization support.
- **Strongly Lindelof / countably based** (Defs 3.3-3.4, Prop 3.4).
- **Prop 2.4**: σ-complete boolean algebra ↔ countably additive (routine, deferred).

## 9. Free / Presented σ-frames (Madden 1991, Picado-Pultr §IV.2)

Reusable infrastructure for downstream uses: Manuell §2.7 𝔠L (congruence frame
via presentation), Simpson MRS §6 Ran(μ) random σ-frame, Cantor-space measure
(retrofit), pointfree Dedekind reals, biframes, Coz L universal property,
formal-topology / site-style presentations.

**Approach (decided 2026-04-13):** two-layer following Madden 1991 Prop 1.2 +
Picado-Pultr §IV.2, rather than raw term-quotient. Each layer has a concrete
model (downsets / Finset normal forms) — much cleaner than a 15-constructor
`Term` inductive with undecidable word problem.

**On choice:** `Classical.choice` (effectively countable choice) is genuinely
unavoidable for σSup on any quotient-based free σ-frame — given `ℕ → Quotient`
we must pick representatives. Documented at the one use site
(`DownSetSigma.σSup` instance). Alternative would be Vickers-style
basis+covers reformulation of `SigmaFrame` itself; not done.

**DONE:**
- **`LocaleLean/SigmaFrame/DownSetSigma.lean`** — countably-generated lower sets
  of a bounded meet-semilattice `S` form the **free σ-frame on `S`**. Structure
  + `Lattice` + `DistribLattice` + `BoundedOrder` + `SigmaFrame` instance,
  `principal : S → DownSetSigma S` generator, full universal property
  (`liftHom : InfTopHom S M → (DownSetSigma S →σ M)` with uniqueness).
- **`LocaleLean/SigmaFrame/Free.lean`** — `FreeσFrame G := DownSetSigma (MeetGen G)`
  where `MeetGen G := (Finset G)ᵒᵈ` is the free bounded meet-semilattice on `G`
  (meet = union, top = ∅). Composes the two adjunctions; `lift : (G → M) → (FreeσFrame G →σ M)`
  with uniqueness via `Finset.induction_on`.
- **σiSup distributivity** helpers added to `SigmaFrame.lean`
  (`σiSup_inf_eq`, `inf_σiSup_eq`).

**DONE (continued):**
- **`LocaleLean/SigmaFrame/Quotient.lean`** — `SigmaSublocale.Quotient Y` as a
  σ-frame: full lattice/bounded/distrib/σ-frame instances, quotient map
  `mkHom : α →σ Y.Quotient`, and `descend` universal property with uniqueness.
- **`LocaleLean/SigmaSublocale/Generated.lean`** — `generated R` as the smallest
  σ-congruence containing `R` (via sSup); `kernel φ` for any σ-frame hom;
  characterizations `rel_generated`, `le_generated`, `generated_le_kernel`.
- **`LocaleLean/SigmaFrame/Presented.lean`** — `Presented G R` with `unit`,
  `unit_eq_of_R`, `lift`, `lift_unit`, `lift_unique`. Universal property:
  σ-frame homs `Presented G R →σ M` ↔ functions `G → M` respecting `R`.

**TODO:**

1. **Apply to Manuell 𝔠L** (Cor 2.52) — a few lines now that infrastructure exists:
   - 𝔠L = `Presented L (relations from Def 2.46)` with the appropriate relation set
   - Currently deferred per `project_manuell_congruence_frames` memory

2. **Apply to Simpson MRS §6 Ran(μ)** — random σ-frame via presentation; would
   replace the ad-hoc construction in `CantorRandom.lean`.

3. **Apply to Banaschewski-Mulvey frame of reals 𝔏(ℝ)** — for pointfree Dedekind
   reals; presentation given in `docs/StoneCech.pdf` (A1-A5).

**Lean-elaboration notes from this work** (for future sessions):
- Use `letI` not `haveI` for `Encodable` bindings — `haveI` loses defeq through
  the binding, breaking instance resolution at `inferInstanceAs`-style sites.
- Mathlib v4.27 `rcases h : pat with` substitutes the pattern *only on the
  point of `rcases`*, not uniformly. Use `generalize hd : pat = x; cases x with`
  for uniform substitution across LHS and RHS.
- Use `change` not `show` when the goal-shape changes; `show` triggers a style
  linter warning.
- For instance synthesis through `OrderDual`: prefer `abbrev` for type
  synonyms over `def`, since instance resolution unfolds abbrevs.
- `Finset` lattice/union instances require `[DecidableEq G]`; propagate it.

## 9b. Manuell (full formalization plan)

Manuell, *Congruence frames of frames and κ-frames* — we currently have §2.5
(principal congruences), §2.6 (dense/clear), §2.7 (𝔠L via Presented), and
Thm 2.51 σ-frame-hom bridge into `(SigmaSublocale α)ᵒᵈ`.

### Status-by-section

- **§2 Congruence frames of κ-frames** — 95% done. Missing: Lemma 2.27
  (quotient behaviour), §2.8 (congruence tower).
- **§2.8 Congruence tower** — σ-frame level, feasible without new infra.
  Lemma 2.47 (∇ epi), Lemma 2.49 (∇ mono = `nablaHom` injective), Prop 2.56
  (𝔠 on closed quotients), Lemma 2.57 + Cor 2.58 (kernel-closure formulas).
- **§2.9 Clear congruences on frames** — needs `Order.Frame` + pseudocomplement
  (Heyting implication). Mathlib has `Order.Frame`, `Order.HeytingAlgebra`, so
  infra exists. Key results: Lemma 2.42 (clear ↔ distinct principal ideals have
  distinct pseudocomplements), Cor 2.43 (clear frame ↔ Boolean), Thm 2.44 (κ-frame
  clear ↔ quotient of Boolean), Lemma 2.60 (bridge clear ↔ cL structure).
- **§2.10 Boolean congruence frames** — needs §2.9 + rare congruences. Results
  characterizing when cL is Boolean (Cor 2.67, Lemma 2.68, 2.69).
- **§3 Strictly zero-dim biframes** — needs biframe infrastructure (no Mathlib).
  Substantial independent project.
  - §3.1-3.4 Structure theory, coreflection functor ℭ : Frm → StrODBiFrm
  - §3.5 **Skula biframe** (Def 3.32, Prop 3.33) — bridges Top ↔ biframes.
    Genuinely useful for relating formal locales back to classical topology.
  - §3.6-3.7 Morphisms and clear elements of biframes.
- **§4 Reflections/coreflections** — highest MRS payoff.
  - §4.1 Spatial reflection: Def 4.4, Lemma 4.9-4.11, Thm 4.15
    (Ω(L/C) ≅ L/σ(C)). Prime κ-ideals as new structure.
  - §4.2 **κ-Lindelöfication (Thm 4.21)** — for κ=ω₁, this is σ-Lindelöfication;
    *directly feeds Simpson §3 Def 3.3* (strongly Lindelöf) — biggest MRS unlock.
  - §4.3 κ-coherent frames (Def 4.31), Thm 4.36 universal κ-Lindelöfication.

### Unlock map (what each section pays back)

| Section | Pays back |
|---|---|
| §2.8 | completes Thm 2.51 (nabla is mono+epi), enables kernel computations |
| §2.9 | Boolean characterization; prereq for §2.10, §3.4 |
| §2.10 | when cL = cL (tower stabilization), rarely load-bearing |
| §3.1-3.4 | categorical closure — elegant, not critical for MRS |
| §3.5 Skula | topology ↔ biframe bridge; useful for spatial examples |
| §4.1 spatial reflection | "does L have enough points?" — relevant everywhere in MRS |
| §4.2 σ-Lindelöfication | **directly unlocks Simpson §3 strongly Lindelöf** |
| §4.3 κ-coherent | compact-locale-adjacent machinery |

### Priority ordering (MRS-oriented)

1. §2.8 + Lemma 2.27 — close §2 cleanly.
2. §4.1 + §4.2 — spatial reflection & σ-Lindelöfication, direct MRS payoff.
3. §3.5 Skula (if biframe infra built) — topology bridge.
4. §2.9 + §2.10 — polish/completeness.
5. §3.1-3.4 StrZDBif structure — categorical closure.
6. §4.3 κ-coherent — final polish.

Realistic scoping: §2.8 + Lemma 2.27 in 1 session; §4.1 in 1-2; §4.2 in 2-3;
biframe infra + §3.5 in 3-5; remainder 3-5 sessions. Total ≥ 10 sessions.

## 10. Constructivization (MRS Section 7, future work)

Simpson notes the paper is classical (ZF+DC) and flags constructivization as future work.
Key issues:
- Weights on opens may not be Dedekind reals; need generalized reals approximated from below by rationals.
- Extending to sublocale lattice needs even more complex real number notion.
- Our formalization preference for constructivity may require addressing these from the start.
