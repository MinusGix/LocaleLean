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

**DONE (2026-09-06, PROB-01D):**
- `SigmaSublocale.isFitted_of_closedSub_eq_sInf` proves Condition 2 ⇒ 1 using
  open/closed constraints and the coframe law.
- `RegularFitted.isFitted_opens` proves fittedness for regular second-countable
  spaces. `CantorSpace.opens_isFitted` supplies the concrete Cantor case.
- `Integration/RandomCantor.lean` constructs the random quotient probability
  valuation and preserves rational simple expectations, with concrete coin-flip examples.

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
- **Example 4.7** (`Measure/Euclidean.lean`): Lebesgue measure on every σ-sublocale
  of a Euclidean space. See [the guide](docs/EUCLIDEAN_MEASURE.md).
  - `volumeSub_isometry`: invariance under every isometry. The general fact
    `outerSub_pullback_eq` (`Measure/Invariance.lean`) does not need fittedness.
  - `ofSetEmbedding` (`SigmaSublocale/OfSet.lean`): the powerset of a T₁ space embeds
    in its sublocales, taking unions to joins. `volumeSub_ofSet` gives Lebesgue
    outer measure on every subset.
  - `exists_positive_overlap`, `rational_overlap`: why there is no contradiction.
    Banach–Tarski itself is not formalized.
  - `exists_vitali` (`Measure/Vitali.lean`): a Vitali set `V` and a disjoint translate
    whose overlap, as sublocales, has positive measure and no points.
  - `exists_full_partition` (`Measure/VitaliPartition.lean`): space is a disjoint union
    of infinitely many translates of one set, whose sublocales have an intersection of
    full measure in every open set. The intersection contains `aeSub volume`
    (`Measure/AlmostEverywhere.lean`), which extends `Ran` to infinite measures.
- **Zero-one law for sublocales** ([guide](docs/ZERO_ONE.md)). A countable
  measure-preserving action is ergodic iff every invariant sublocale is null or
  contains the random part (`ergodicSMul_iff`, `Measure/ZeroOne.lean`). It is minimal iff
  every nonempty invariant sublocale is dense (`isMinimal_iff`,
  `SigmaSublocale/Invariant.lean`). For translations of Euclidean space see
  `Measure/EuclideanZeroOne.lean`.
- **The same law without points** ([guide](docs/ZERO_ONE.md#without-points)). On any
  fitted σ-frame every stable sublocale is locally null or contains the random part iff
  each open that is not of full measure is eventually left (`exits_iff`,
  `Measure/PointfreeZeroOne.lean`). For a finite measure on a space the second condition
  is ergodicity (`ergodic_iff_exits`, `Measure/ErgodicExit.lean`). Uniqueness of the
  invariant law suffices (`zero_one_of_unique`, `Integration/UniqueZeroOne.lean`).
  Kolmogorov, Hewitt–Savage and shift laws for regions of the pointless coin space are in
  `Integration/CoinZeroOne.lean`.
- **Minimal but not ergodic** ([guide](docs/ZERO_ONE.md#minimal-but-not-ergodic)). On a
  faithful space the zero-one law makes every nonempty stable sublocale dense. The converse
  fails for the shift on sequences random for either of two coins (`minimal_not_ergodic`,
  `Integration/MinimalNotErgodic.lean`). The general form takes any two ergodic laws with
  the same null opens (`Integration/TwoErgodicLaws.lean`). Bernoulli shifts are ergodic by
  `BernoulliShift.ergodic_reindex` (`Measure/BernoulliShift.lean`).
- **Infinite measures** ([guide](docs/ZERO_ONE.md#infinite-measures)). For one map the exit
  condition is ergodicity together with recurrence (`exits_iff_ergodic_and_conservative`),
  and for a countable group it is ergodicity (`exits_iff_ergodicSMul`), both in
  `Measure/InfiniteExit.lean`. Random Euclidean space has no points and infinite measure,
  and a region that dense translations send into itself is null or everything
  (`Integration/InfiniteRandom.lean`).
- **Random walks** ([guide](docs/ZERO_ONE.md#random-walks)). For a Markov chain on
  countably many states the exit condition, the zero-one law and minimality of the random
  space all say that the chain is irreducible and recurrent, and also that bounded
  subharmonic functions are constant (`Measure/RecurrentChain.lean`,
  `Integration/RandomWalk.lean`). The coin walk on the integers satisfies them exactly
  when the coin is fair (`walk_exits_iff`). The walk that moves `d` coordinates by `d` fair
  coins satisfies them exactly when `d ≤ 2`, which is Pólya's theorem
  (`Measure/Polya.lean`, `Integration/PolyaExit.lean`). The same holds for the simple walk
  on `ℤ ^ d` (`simple_polya`, `Integration/SimpleWalk.lean`).
- **Uncountable state spaces** ([guide](docs/ZERO_ONE.md#uncountably-many-states)). With a
  reference measure in place of counting, the zero-one law says that measurable sets of
  positive measure are visited, and minimality says that open ones are
  (`Measure/GeneralChain.lean`, `Integration/GeneralWalk.lean`). A recurrent walk along an
  action satisfies the law exactly when the action is ergodic (`along_iff_ergodic`,
  `Integration/WalkAlong.lean`).
- **Walks on Euclidean space** ([guide](docs/ZERO_ONE.md#steps-in-euclidean-space)). A walk with
  finitely many steps and their negatives satisfies the zero-one law for Lebesgue measure exactly
  when the sums of the steps are dense and the dimension is at most two (`walk_zero_one_iff`,
  `Integration/WalkDimension.lean`). The number of steps does not matter. The positive half
  holds on every space of at most quadratic growth (`growth_iff_ergodic`,
  `Integration/WalkGrowth.lean`).
- **Steps without symmetry** ([guide](docs/ZERO_ONE.md#steps-of-finite-mean)). On the line, a walk
  with any random step of finite mean satisfies the zero-one law exactly when the mean is zero
  and the support of the step generates a dense group (`mean_zero_one_iff`,
  `Integration/MeanWalk.lean`). In the plane the same holds for every step of finite second
  moment ([guide](docs/ZERO_ONE.md#steps-in-the-plane), `plane_zero_one_iff`,
  `Integration/PlaneWalk.lean`), for example for Pearson's random walk (`pearson`).
- **Joinings** ([guide](docs/JOININGS.md)). For two ergodic systems the joinings are exactly the
  invariant laws of the product of the two random spaces (`joiningEquiv`,
  `Integration/Joinings.lean`), so disjointness is unique ergodicity of that product
  (`disjoint_iff_unique`). A rotation is disjoint from a system exactly when the product is
  ergodic (`disjoint_rotation_iff`, `Integration/RotationDisjoint.lean`), for example fair
  coins and an irrational rotation of the circle (`coins_disjoint_circle`). Common factors are
  regions of the product: each region has a largest common factor (`le_fibre_iff_exists`,
  `Integration/CommonFactor.lean`), and for homeomorphisms of Polish spaces the region of every
  common factor carries a joining (`exists_joining_on_fibre`,
  `Integration/CommonFactorJoining.lean`), so disjoint systems have none (`trivial_of_disjoint`).
  A joining comes from a common factor exactly when three steps back and forth have the same law
  as one (`isZigzag_iff`, `measurable_factor_iff`, `Measure/Zigzag.lean`).
- **When random parts meet** ([guide](docs/ZERO_ONE.md#when-do-random-parts-meet)). For
  finite measures: when some nonempty closed set is charged everywhere by all of them
  (`Integration/RandomMeet.lean`). The meet is the join of the smallest dense parts of
  those closed sets (`iInf_ran_eq_sSup`). For two ergodic laws of one map: when their null opens
  agree (`ran_inf_ne_bot_iff`). The same holds for infinite laws and for countable families
  of maps (`randomPart_inf_ne_bot_iff`, `Integration/TwoInfiniteLaws.lean`).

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

- **Prop 3.11**. Pullback along a σ-frame hom preserves arbitrary infima
  and binary suprema, with no fittedness assumption. In
  [PullbackSublocale.lean](LocaleLean/PullbackSublocale.lean),
  `closed_open_principal` and `eq_sInf_closed_open` implement the
  principal decomposition (Manuell Lemma 2.17 and Corollary 2.18)
  in the reversed order of σ-sublocales. Pullback preserves both
  generators. Apply the coframe law twice to get `pullback_sup`.
  The direct image is left adjoint to pullback. The general formula
  `pullback_eq_sInf_constraints` gives one open and closed constraint per
  related pair. By `pullback_unique`, the action on opens determines the
  entire map preserving arbitrary meets and finite joins.
  The dual hom `pullbackHom` preserves composition and identity.
  `pullback_sup_of_fitted` is retained as a specialization.

<details>
<summary>Earlier approaches to pullback, April 2026</summary>

**The `pullback_sup` problem (detailed analysis, 2026-04-09):**

  The hard direction was `pullback f (Z₁ ⊔ Z₂) ≤ pullback f Z₁ ⊔ pullback f Z₂`.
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

The earlier fitted proof used the coframe law with just opens.
Adding closed generators gives the general proof above.

</details>

  - `le_openSub_nucleus` as originally stated is **false**. Counterexample:
    `C = openSub({1})`, `a = ∅` on `P({1,2})`: nucleus `j(∅) = {2}`, but
    `C ≤ openSub({2})` fails (x = {1}, y = ∅ satisfy openSub({2}) but not C).
    Fittedness for regular second-countable spaces is now proved by Condition 2 ⇒ 1,
    using open/closed constraints and the coframe law.

**OPEN (in priority order for extensions):**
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
- **`LocaleLean/SigmaFrame/PresentedRel.lean`** (2026-04-16) — `PresentedRel G R`
  for relations on σ-frame *expressions* `R : FreeσFrame G → FreeσFrame G → Prop`.
  Generalises `Presented` (which was restricted to generator–generator relations).
  Has `unit`, `quot`, `quotHom`, `liftHom`/`liftHom_unique`, `lift`/`lift_unit`/
  `lift_unique`. Needed for B–M 𝔏(ℝ) whose four relations equate σ-frame
  expressions.
- **`LocaleLean/Reals.lean`** (2026-04-16) — 𝔏(ℝ), the Banaschewski–Mulvey
  pointfree frame of reals. `RealGen := ℚ × ℚ`; `Reals.relation` is an
  inductive R1/R2/R3/R4 matching Picado–Pultr XIV.1.1 verbatim; `Reals :=
  PresentedRel RealGen relation` with `gen p q`, `gen_inf_gen` (R1),
  `gen_sup_gen` (R2), `gen_eq_σiSup_interp` (R3), `top_eq_σiSup_gen` (R4),
  `gen_eq_bot_of_ge` (corollary: degenerate pairs are ⊥), plus the universal
  property `lift`/`lift_gen`/`lift_unique`. Sorry-free.
- **`LocaleLean/Reals/ToOpens.lean`** (2026-04-16) — canonical σ-frame hom
  `Reals.toOpens : Reals →σ TopologicalSpace.Opens ℝ`, sending each generator
  `gen p q` to the classical open interval `Set.Ioo (↑p) (↑q)`. Verifies all
  four relations hold topologically (R1 = `Ioo_inter_Ioo`, R2 = `Ioo_union_Ioo'`,
  R3 = density of ℚ in ℝ, R4 = every real has rational neighbours). Witnesses
  that 𝔏(ℝ) models the same open-set data as classical ℝ topology (the map is
  the spatial comparison, not an isomorphism). Added `SigmaFrameHom.map_σiSup`
  as a general helper.
- **`LocaleLean/Reals/Point.lean`** (2026-04-16) — `pointOfReal : ℝ → Point Reals`
  sending each real `x` to the σ-frame hom `Reals →σ Prop` whose value on
  `gen p q` is the proposition `↑p < x ∧ x < ↑q`. Verifies R1–R4 on `Prop` (R1/R2
  elementary, R3 via density, R4 via rational covering). Proves `pointOfReal`
  is injective (separation by any rational between two distinct reals). Added
  `Point.σiSup_prop_iff : σiSup s ↔ ∃ i, s i` as a helper next to the existing
  `σSup_prop_iff`. The other direction (`Point Reals → ℝ`) needs completeness
  and isn't done; this "easy direction" is what's immediately usable.

**TODO:**

1. **Apply to Manuell 𝔠L** (Cor 2.52) — a few lines now that infrastructure exists:
   - 𝔠L = `Presented L (relations from Def 2.46)` with the appropriate relation set
   - Currently deferred per `project_manuell_congruence_frames` memory

2. **Apply to Simpson MRS §6 Ran(μ)** — random σ-frame via presentation; would
   replace the ad-hoc construction in `CantorRandom.lean`.

3. **𝔏(ℝ) extension followups** (triaged 2026-04-16). Core is done; remaining
   useful items, by effort:

   **Small (single session):**
   - [x] `gen_eq_bot_iff : gen p q = ⊥ ↔ q ≤ p` (2026-04-16, in `Reals/ToOpens.lean`)
   - [x] Subset monotonicity `gen_le_gen : p ≤ p' → q' ≤ q → gen p' q' ≤ gen p q`
     (2026-04-16, in `Reals.lean`)
   - [x] `toOpens_surjective : Function.Surjective Reals.toOpens` (2026-04-16,
     in `Reals/ToOpens.lean`) with explicit `ofOpen : Opens ℝ → Reals` as
     section. Uses `Real.isTopologicalBasis_Ioo_rat`.
   - [~] `pointOfReal_lt_iff` — ABANDONED as proposed: no canonical `<` on
     `Point Reals`, and the natural pointwise `≤` (via `α → Prop`) collapses
     to injectivity because ℝ is T1. Replaced with the membership bridge
     (next item), which is what's actually useful.
   - [x] `pointOfReal_mem_iff : pointOfReal x a ↔ (x : ℝ) ∈ toOpens a` (and
     helper `pointOfOpens : ℝ → (Opens ℝ →σ Prop)`, plus the factoring
     `pointOfReal x = (pointOfOpens x).comp toOpens`; 2026-04-16, in
     `Reals/Point.lean`). Bridges the two comparison maps.

   **Medium (2–3 sessions):**
   - [x] `realOfPoint : Point Reals → ℝ` + bijection `Point Reals ≃ ℝ` landed
     2026-04-16 (`Reals/Point.lean`). Both round-trips proved. Reverse round-trip
     uses `upperCut` + the **cut-touching lemma** `sSup lowerCut = sInf upperCut`
     (proved by R2 contradiction on gap rationals) + R3 (forward) / R1 (backward)
     for the generator agreement step. `pointEquivReal : Point Reals ≃ ℝ` is the
     packaged equivalence.
   - [x] **Basis decomposition** landed 2026-04-16 (`Reals.lean`). Both forms:
     - **Weak**: `a = σiSup (fun pq => gen pq.1 pq.2 ⊓ a)` via R4 + σ-distrib.
     - **Strong**: `a = σiSup (fun pq => if gen pq.1 pq.2 ≤ a then gen pq.1 pq.2
       else ⊥)`. Proved via `Quotient.ind` + new helper
       `DownSetSigma.exists_eq_σSup_principal_or_bot` + `finset_inf_gens_form`
       (R1 compaction of finite gen meets to single gens). Uses classical
       `Decidable (gen pq ≤ a)`.
   - [x] **Classical spatiality** `Reals ≃ Opens ℝ` + `Order.Frame Reals`
     landed 2026-04-16 (`Reals/Spatiality.lean`). Needs Heine–Borel (classical).
     Chain lemma `gen_le_finset_sup_of_cover` by strong induction on `F.card`
     with rational-point extension + R2 gluing. Cover reflection
     `gen_le_of_intervalOpens_subset` via R3 interpolation + `IsCompact.elim_finite_subcover_image`.
     Spatiality (`toOpens_injective`) via basis decomp + cover reflection.
     Frame structure transported via OrderIso `realsEquivOpens`.

### Open followups (remaining)

   **Small–medium (single session each):**
   - [x] **Lebesgue measure on `Reals` (transport)** landed 2026-04-16
     (`Reals/Lebesgue.lean`): `lebesgue := volume ∘ (toOpens ·)`, four
     SigmaValuation axioms transport via `SigmaFrameHom.map_*`. Plus
     `lebesgue_gen` (= `ofReal (q-p)`), `IsSigmaFiniteValuation` instance
     (cover `n ↦ gen (-n) n`), and `outerLebesgueFilter` /
     `outerSub_lebesgue_openSub_gen`.
   - [ ] **`Reals.lebesgue` followups (small)**:
     - [x] `lebesgue_top = ⊤` landed 2026-04-16 (`Real.volume_univ`).
     - [x] `lebesgueIoo p q := lebesgue.restrict (gen p q)` finite restriction
       landed 2026-04-16. Required adding `SigmaValuation.restrict` general
       construction in `Measure/SigmaValuation.lean` (works on any σ-frame;
       uses `inf_sup_left` + `inf_σSup_eq` for modular/σ-cont) and a
       `restrict_isFiniteValuation` instance gated on `μ a ≠ ⊤`.
     - [x] `lebesgue.StablySigmaContinuous` landed 2026-04-16 — one-liner
       via `stablySigmaContinuous_of_sigmaFrame`.
     - [x] **`Ran(lebesgueIoo p q)` pointlessness** landed 2026-04-16
       (`Reals/Random.lean`). Lebesgue analogue of MRS Example 6.5: no
       `pointOfReal x` lives in the random sublocale of any bounded
       Lebesgue. Mirrors CantorRandom proof structure (does NOT require
       `IsFitted Reals`; uses `sInf_le` + the fact that `openComplReal x`
       has full `lebesgueIoo p q` measure since singletons are
       Lebesgue-null).
     - [ ] **Explicit `outerSub` on closed sublocales** — BLOCKED by
       `IsFitted Reals`. Theorems in `Measure/MeasureCongr.lean` like
       `outerSub_closedSub` all take `IsFitted α` as an explicit argument.
       `IsFitted (Opens ℝ)` now follows from `RegularFitted.isFitted_opens`.
       The remaining step for this interface is transport to the pointfree
       `Reals` presentation through its spatial equivalence; that specialization
       has not been added in the Cantor PROB-01D milestone.
   - [ ] **Lebesgue measure on `Reals` (pointfree/direct)** — same target but
     defined on generators via `μ(gen p q) := max 0 (q - p)` and verified on
     R1–R4 without transport. More "in the spirit" of pointfree analysis but
     longer. Now redundant for the value (the transport version is canonical),
     but still interesting as evidence that the pointfree definition matches
     the classical one.
   - [x] **`C(X) := Reals →σ X`** initial scaffolding landed 2026-04-16
     (`Reals/Continuous.lean`):
     - `propEmbed X : Prop →σ X` — canonical 2-element embedding (classical),
       sending `True ↦ ⊤`, `False ↦ ⊥`. General-purpose, useful beyond C(X).
     - `C X := Reals →σ X` — abbrev (so all SigmaFrameHom API is available).
     - `C.ofReal x` — constant function via `propEmbed.comp (pointOfReal x)`.
     - `C.ofReal_gen_of_mem` / `C.ofReal_gen_of_not_mem` — value at generators.
     **Followups landed 2026-04-16**:
     - Pointwise `PartialOrder` on `α →σ β` (`SigmaFrameHom.lean`):
       `PartialOrder.lift` from the injective `DFunLike.coe`. Plus
       `comp_le_comp_left` / `right` (composition is monotone in both args).
     - `Reals.upperRay p : Reals` — the open ray `(p, ∞)`, with
       `toOpens_upperRay` and `pointOfReal_upperRay = ((p : ℝ) < x)`.
     - `Reals.C.AnLE` — analytic order on `C X` via upper rays, with
       refl/trans, "pointwise refines analytic", and the key bridge
       `ofReal_AnLE_ofReal_iff [Nontrivial X] : AnLE (ofReal x) (ofReal y)
       ↔ x ≤ y`. Helper: `propEmbed_le_propEmbed_iff` reflects order on
       Prop into a non-trivial codomain.
     - `Reals.C.pullback (g : X →σ Y) (f : C X) : C Y` — pullback along
       a locale map (just `g.comp f`), with `pullback_id`, `pullback_comp`,
       `pullback_mono`, `pullback_anMono`, `pullback_ofReal`. Helper:
       `comp_propEmbed` says `propEmbed` is unique up to post-composition.
     **Followup landed 2026-04-17**:
     - `Reals.hom_ext` (in `Reals.lean`): σ-frame homs `Reals →σ M` agreeing
       on every `gen p q` are equal. Proved via `Reals.lift_unique` chained
       with `FreeσFrame.lift_unique` through `quotHom`.
     - `Reals.lowerRay q : Reals` — symmetric to `upperRay`, the open ray
       `(-∞, q)` as `σSup_n (gen (q-n) q)`. With `toOpens_lowerRay`,
       `pointOfReal_lowerRay`, `ofReal_lowerRay`.
     - `Reals.gen_eq_upperRay_inf_lowerRay`: `gen p q = upperRay p ⊓ lowerRay q`.
       Proved via spatiality (`toOpens_injective` + classical
       `Set.Ioi_inter_Iio`).
     - `Reals.hom_ext_of_agree_on_rays`: σ-frame homs agreeing on all upper
       and lower rays are equal. Quick corollary of the above.
     **Open followups**: pointwise sup/inf on `C X` (non-trivial — pointwise
     meet doesn't preserve σSup, so needs a tensor-product / co-product
     approach); bridge to classical continuous `X → ℝ` for `X = Opens X_top`;
     specific subspaces of `C X` (bounded, locally bounded, …); a partial
     order on `C X` via both upper and lower rays (would be antisymmetric
     by `hom_ext_of_agree_on_rays`).
   - [ ] `Reals` as a topological space — give `Point Reals` the topology
     inherited via the bijection with `ℝ`. Minor but closes a gap.

   **Bigger (multi-session):**
   - [ ] **Pointfree arithmetic on `Reals`** — addition `+ : Reals × Reals → Reals`
     (or really tensor product version) as a σ-frame hom, multiplication,
     order. Each operation is its own presentation construction (BM §2).
     This is what gives 𝔏(ℝ) its "analytic" content.
   - [ ] **Mathlib upstream** — `Reals`, `PresentedRel`, basis decomp, the whole
     `SigmaFrame/SigmaSublocale` stack could be Mathlib-worthy. Needs
     naming conventions, docstring polish, careful dependency check.

   **Not attempting:**
   - Constructive spatiality: known to fail (Banaschewski — equivalent to LPO).
   - Spatial approximation in constructive setting: would require entirely
     different formalism (formal topology / inductive generation).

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

## 9b. Manuell (sequential plan — top-down through the paper)

We commit to working through Manuell, *Congruence frames of frames and
κ-frames*, **in paper order**, refusing to skip ahead. Past sessions tried
to reach §4 corollaries on top of partial §1/§2 foundations, repeatedly hit
"this needs the right adjoint / `ℌ_κ L` as a frame / a points object that
isn't built yet", and patched around it. This roadmap stops that pattern.

Status legend: ✅ done · 🚧 partial · ⏳ pending · ⛔ blocked-on-prereq.

### §1 Background — load-bearing prerequisites

- ✅ §1.1 Frames / κ-frames — `LocaleLean/SigmaFrame.lean`, `SigmaFrameHom.lean`.
- 🚧 §1.2 Regular / completely regular σ-frames — `LocaleLean/SigmaFrame/Regular.lean`:
  ✅ `RatherBelow` (≺σ), `CompletelyBelow` (≺≺σ, interpolating relation),
  `IsRegularσFrame`, `IsCompletelyRegularσFrame`, `IsZeroDimensionalσFrame`
  (+ implications between them); `SigmaFrameHom.IsDense`, `IsCodense`;
  ✅ codense hom from regular σ-frame is injective
  (`IsCodense.injective_of_regular_domain`).
  ✅ Binary joins and meets preserve approximation. Under σ-regularity
  `IsRegularσFrame.interpolates` and `completelyBelow_iff` identify
  the two approximation relations. See [Normal](LocaleLean/SigmaFrame/Normal.lean)
  and [rational cozero scales](LocaleLean/LowerReals/Cozero.lean).
- 🚧 §1.3 **Heyting algebras and right adjoints**.
  - ✅ Right adjoint `f_* : M → L` of any σ-frame hom `f : L →σ M` from a frame
    source (`SigmaFrameHom.rightAdjoint`, `galoisConnection_of_sSup_preserving`,
    `rightAdjoint_{top,inf,sInf,iInf}`); `FrameHom.rightAdjoint` unconditional
    Galois wrapper.
  - ✅ `cℓ = ∇̃_• ∘ (∇̃_•)_* : 𝔠L → 𝔠L` — `genClosure` (extensive, monotone,
    idempotent) plus `generalizedClosedStar_eq_rightAdjoint` packaging.
  - ✅ `clearIdeal = (∇̃_•)_* ∘ ∇̃_• : ℌ_κ L → ℌ_κ L` (`∂` operator on the
    ideal side) — extensive, monotone, idempotent, triangle identity.
  - ⏳ **Manuell Cor 2.36 — `generalizedClosed (clearIdeal I) = clearCongr I`**.
    Identifies the meet-iff `clearCongr I : SigmaSublocale α` with
    `cℓ(∇̃_I)`. Genuinely deep: load-bearing for §2.6↔§2.7 link and for
    Cor 2.58 / Lemma 4.9 in §4.1.
  - ⏳ `clearIdeal_bot = ⊥` — trivial follow-up using `generalizedClosed_injective`.
  - ⏳ Pseudocomplement `a*` on σ-frames (when defined); Mathlib already provides
    it on full frames via `HeytingAlgebra`.
  - Later: `ℌ_κ L ⇄ 𝔠L` biframe-side closure, `χ_*` in §3.
- ✅ §1.4 **Σ ⊣ Ω adjunction** between κ-spaces and κ-frames.
  - ✅ `𝟚` via `Prop`; `Point α := α →σ Prop`; `Point α ≃ {P : SigmaIdeal // IsPrime P}`
    (`LocaleLean/Point.lean`).
  - ✅ `KSpace`, `KSpace.Opens` as `SigmaFrame`; `Sigma.toKSpace` with basic
    κ-opens; unit `σ_L = Sigma.unitHom : α →σ ΩΣα` (`LocaleLean/KSpace.lean`).
  - ✅ `KSpaceMap X Y` (continuous κ-maps), `Omega` functor on morphisms,
    `Sigma.sigmaMap` functor on morphisms, counit `KSpace.counit : X → ΣΩX`.
  - ✅ **Hom-set bijection** `Sigma.homEquiv : KSpaceMap X (Σα) ≃ α →σ ΩX`
    (`LocaleLean/KSpace/Adjunction.lean`).
  - ✅ **Manuell Lemma 4.4** — `unitHom_injective_iff : Function.Injective σ_L ↔
    IsSpatialσFrame α`, both directions.
  - ✅ **Sobriety** `KSpace.IsSober X := Bijective (counit X)`; `Σα` is always
    sober (`Sigma.toKSpace_isSober`).
  - Currently `IsSpatialσFrame` is defined via Prop 4.5 to dodge needing
    `ΣL`; Thm 4.15 (`ΩΣ(L/C) ≅ L/σ(C)`) requires the full adjunction.
- 🚧 §1.5 **Frames of σ-ideals `ℌ_κ L`** — `LocaleLean/SigmaIdealFrame.lean`:
  ✅ `Order.Frame (SigmaIdeal α)` via the σ-distributive law lifted from `α`
  (`inf_mem_generated_image` + `inf_sSup_le_iSup_inf`); ✅ `SigmaFrame` instance
  derived; ✅ `principalHom : α →σ SigmaIdeal α`; ✅ `generated S` with
  universal property (`generated_le`); ✅ `isLindelof_sigmaIdealFrame`
  (Cor 2.53 for `ℌ_κ L`, via `InGen.exists_countable`); ✅ **Universal
  property as free frame on `L`-as-σ-frame** — `liftFrame`, `liftFrameHom`,
  `liftFrameHom_unique`, `liftFrameHom_comp_principalHom`,
  `liftFrameHomEquiv` (hom-set bijection
  `(α →σ M) ≃ FrameHom (SigmaIdeal α) M`); ✅ **Quotient characterization** —
  `DownSetSigma.toSigmaIdealHom` with generator-dependent
  (`toSigmaIdealHom_eq_generated_of_countGen`) and generator-free
  (`toSigmaIdealHom_eq_generated_carrier`) formulas, surjectivity onto
  countably-generated σ-ideals, and a clean kernel characterization
  `toSigmaIdealHom_eq_iff`; ✅ ergonomic `DownSetSigma.liftHom_le_of_mem`
  and `principal_le_liftHom_of_mem` wrappers.
  ⏳ Remaining: Lindelöf-style characterizations in `ℌ_κ L` (needed by §4.2).
- 🚧 §1.6 Compact / κ-Lindelöf frames — `LocaleLean/SigmaFrame/Lindelof.lean`:
  ✅ `IsCompactElem`, `IsLindelofElem`, `IsCompact`, `IsLindelof`,
  `IsNoetherian`; complemented-element inheritance; frame-level + element-level
  order-iso transport; closure under countable/binary joins
  (`IsLindelofElem.σSup`, `.sup`, `IsCompactElem.sup`); subframe inheritance
  (`IsLindelofElem.of_frameHom_injective`); `Frame.StrongInclusion` structure
  with all six axioms + API (`mono_left/right`, `rel_inf`, `sup_rel`,
  `interpolates₂`, `compl_compl_mono`); `≺≺σ` redefined as largest
  interpolating sub-relation of `≺σ` (Manuell-faithful); `≺σ` and `≺≺σ`
  closed under `inf_congr`, `sup_congr`, `compl_flip`;
  `StrongInclusion.ofCompletelyRegular` assembles the canonical strong
  inclusion on any completely regular frame.
  ⏳ Remaining: Stone-Čech style compactifications (substantial; blocks §1.7
  `Coz L`).
- 🚧 §1.7 **Cozero elements** — `LocaleLean/SigmaFrame/Cozero.lean`:
  ✅ `IsCozero` predicate; closure under `⊥`, `⊤`, `⊓` (`inf_congr`-based),
  `⊔`, countable `σSup`; full `SigmaFrame` instance on `↥(Coz α)`;
  injective σ-frame hom `Coz.valHom : Coz α →σ α`.
  ✅ `Coz.completelyRegular` for every σ-frame via
  `CompletelyBelow.cozero_separator`. The stronger meet rule originally
  proposed forces all elements to be complemented and fails on
  [the three-element chain](LocaleLean/SigmaFrame/RegularCounterexample.lean).
  ⏳ Lindelöf-style characterizations in `ℌ_κ L` for §4.2.
- ⏳ §1.8 Coherent / κ-coherent frames. Prereq for §4.3.
- ⏳ §1.9 Biframes — only needed for §3 onward.

### §2 Frames of congruences

- ✅ §2.1–2.4 covered by `SigmaSublocale`/`CongruenceFrame`/`Congruence/Quotient`
  infrastructure (no new math; retrofit is naming/narrative only).
- ✅ §2.5 Closed/open congruences — `Principal.lean` (Lemmas 2.13, 2.17,
  Cor 2.18/2.19, Lemma 2.21).
- ✅ **Lemma 2.16** (closed + open halves) — `manuell_2_16_closed/open` in
  `Congruence/Quotient.lean`, forwarding to `{closed,open}Sub_inf_rel`.
- ✅ **Lemma 2.27** (quotient by `∇_[a]`) — `Congruence/Quotient.lean`.
- ✅ **Cor 2.28** — `closedSub_inf_eq_iff_rel`.
- ✅ **Cor 2.30** — `comap_genClosure_pushforward`:
  `comap C (genClosure (pushforward hAC)) = C ⊓ genClosure A` for `A ≤ C`.
  Landed in `LocaleLean/SigmaSublocale/QuotientEquiv.lean` alongside the
  MRS Prop 3.12 iso core (`comap`/`pushforward` + inverses + mono),
  `comap_sInf_of_nonempty`, and `mk_mem_generalizedClosedStar_pushforward_iff`
  (σ-ideal correspondence `mk a ∈ gCS (pushforward hAC) ↔ a ∈ gCS A`).
- ✅ §2.6 Dense congruences — `Dense.lean` (`densestSub`, `clearCongr`,
  maximality); ✅ Cor 2.37 (`clearCongr_iff_principal_himp_eq`);
  ✅ Def 2.40 + Lemma 2.42 (`IsClear α ↔ principal-pseudocomplement injective`).
  ⏳ Cor 2.36 (`clearCongr I = genClosure (generalizedClosed I)`) deferred
  — would unlock Lemma 2.41.
- 🚧 §2.7 Congruence κ-frames — `CongruenceFrame.lean`, `Tower.lean`,
  `Thm251.lean`, `Madden.lean` give 𝔠L, ∇/Δ generators, complementarity,
  universal property `lift`, `nabla` mono+epi (Lemmas 2.47, 2.49), `toSub`
  embedding `𝔠L →σ (SigmaSublocale α)ᵒᵈ`, `delta_sup` (Δ takes ⊔ to ⊓),
  `exists_normalForm` (every element of 𝔠L is a σSup of `∇_a ⊓ Δ_b`),
  and **Madden Prop 5.1 full bijection** `maddenEquiv :
  SigmaIdeal (CongruenceFrame α) ≃ SigmaSublocale α` (both directions).

  **Terminology clarification (Manuell uses "CL" for two different things):**
  - Our `CongruenceFrame α` = Manuell's σ-frame "CL" presented by `∇, Δ`
    generators (§2.7 Def 2.46). Only a σ-frame.
  - Our `SigmaSublocale α` = Manuell's "congruence lattice CL" (§2.5).
    Coframe (so dual is a frame — this is Cor 2.52's "CL is a frame").

  **Cor 2.52 as landed fact.** "The lattice of congruences is a frame" is
  `Order.Coframe (SigmaSublocale α)` (already present) with the dual being
  a frame. The "`CL ≅ Hκ ∘ C`" half is `maddenEquiv`. No new instance on
  `CongruenceFrame α` needed.

  **cℓ / ∂_I live on `SigmaSublocale α`** (Manuell §2.6). Our `clearCongr :
  SigmaIdeal α → SigmaSublocale α` already is Manuell's `∂_I`. Our
  `genClosure` is Manuell's `cℓ`. The ROADMAP's earlier phrasing
  "∂_I as an element of 𝔠L" was misleading — the paper puts ∂_I in `𝒞L`
  (= our `SigmaSublocale α`), which is where it already is.

  Remaining (the A-rev sequence):
  - **A-rev1**: Upgrade `maddenEquiv` from `Equiv` to an `OrderIso` /
    σ-frame iso (antitone on each side; the pair sends finer σ-ideals to
    coarser congruences).
  - **A-rev2**: Package Cor 2.52 as a named theorem (`congruence_lattice_isFrame`
    or similar) referring to the coframe structure + Madden iso. Narrative.
  - **A-rev3**: Prop 2.55 — `SigmaSublocale α` (dualized) is a
    zero-dimensional frame; `∇̃ : Hκ L → CL` is an injective frame hom
    (strengthening existing `generalizedClosedHom`); `C(L/C)` identified
    with `CL / ∇_C`.
  - ✅ **A-rev4**: Lemma 2.57 (`lemma_2_57`) and Cor 2.58 first half
    (`genClosure_kernel_congruenceMap`) landed in
    `LocaleLean/Congruence/Lemma257.lean`. Also adds the congruence
    functor on morphisms `congruenceMap : (α →σ β) → (𝔠L →σ 𝔠M)` and
    commutation `congruenceMap_comp_nablaHom`.
    ⏳ Remaining: surjective case of Cor 2.58 (`ker (Cf) = ∇̃_{ker f}`
    when `f` surjective). Manuell's proof route: specialize to quotient
    maps `f : L ↠ L/C`, then use Prop 2.56 (C(L/C) ≅ CL/∇̃_C); the kernel
    of the composed `CL → C(L/C) ≅ CL/∇̃_C` is then `∇̃_C` by construction.
    Needs: (a) `DecidableEq` on σ-frame quotients (or pick a specific
    quotient presentation with decidable equality), (b) lifting
    `comapOrderIso` to the `CongruenceFrame` level, (c) identifying the
    kernel of a quotient map in SigmaSublocale (CongruenceFrame α).
  - ✅ **A-rev5**: Lemma 4.9 (primes of `SigmaSublocale α` ↔ `∂_P` for prime
    `P : SigmaIdeal α`) — both directions landed in
    `LocaleLean/Congruence/Lemma49.lean` as `isManuellPrime_iff_clearCongr`.
    Infrastructure: `IsManuellPrime` (prime of congruence frame in our
    dual-order), `congToIdeal_top`, `idealToCong_top`, `congToIdeal_sup`
    (antitone iso takes joins to meets), `isPrime_iff_isManuellPrime_idealToCong`
    (primality transports along Madden iso), `isManuellPrime_iff_isPrime_congToIdeal`;
    `clearHom : 𝔠L →σ Prop` (σ-frame hom from a prime σ-ideal, via the
    CongruenceFrame universal property applied at Prop),
    `kernel_clearHom_comp_nablaHom` (kernel equals `clearCongr P`),
    `mem_generalizedClosedStar_kernel_iff` (for any σ-frame hom,
    `j ∈ gCS(ker ϕ) ↔ ϕ j = ⊥`),
    `generalizedClosedStar_kernel_isPrime_of_prop` (primeness of the kernel
    ideal for Prop-valued σ-frame homs, via `⊓ = ⊥` on Prop forcing one side
    to be ⊥), and `kernel_eq_clearCongr_pointKernel` (the σ-sublocale kernel
    of any point `f : α →σ Prop` equals `clearCongr (Point.kernel f)`).
    **Backward direction**: `isManuellPrime_clearCongr`.
    **Forward direction** (`clearCongr_of_isManuellPrime`): given Manuell-prime
    `C`, take `J := congToIdeal C` (prime σ-ideal of `𝔠L` via Madden), then
    `ψ := pointOfPrime J : 𝔠L →σ Prop` and `f := ψ ∘ ∇_• : α →σ Prop`. Then
    `Point.kernel f` is prime, and `C = clearCongr (Point.kernel f)` follows
    from `congToIdeal (kernel f) = generalizedClosedStar (kernel ψ) = J =
    congToIdeal C` (Lemma 2.57 + classical DNE on Prop) plus Madden injectivity.
    Unlocks §4.1 finish (Cor 4.12, 4.13, Thm 4.15).
- 🚧 §2.8 Congruence tower — Lemma 2.47 (`nabla_epi`) + Lemma 2.49
  (`nabla_injective`) + ✅ **Lemma 2.59**
  (`nablaHom_bijective_iff_complementedLattice`). Remaining: tower stabilization
  for κ-frames.
- ⛔ §2.9 Clear congruences on frames — needs Heyting (§1.3) plus the fact
  that we're working with full frames not just σ-frames.
- ⛔ §2.10 Boolean congruence frames — needs §2.9 + rare congruences.

### §3 Strictly zero-dimensional biframes

⛔ blocked on §1.9 (biframes). Substantial independent project. Internal order:
§3.1 → §3.2 → §3.3 → §3.4 → §3.5 (Skula) → §3.6 → §3.7. Skula (§3.5) is the
genuine MRS-payoff piece (bridges classical topology back to formal locales).

### §4 Reflections / coreflections of congruence frames

- 🚧 §4.1 Spatial congruences. Have: Def 4.2 (`IsPrime`), Lemma 4.3, Def 4.4
  via Prop 4.5 (`IsSpatialσFrame`), Lemma 4.10 (`clearCongr_rel_of_prime`),
  Lemma 4.11 (algebraic + sublocale forms). Missing in their stated form:
  - ✅ **Lemma 4.9** (primes of `SigmaSublocale α` ↔ `∂_P`) — landed in
    `LocaleLean/Congruence/Lemma49.lean` as `isManuellPrime_iff_clearCongr`
    (both directions); also packaged as `manuellPrimeEquiv` (bijection
    `{P // P.IsPrime} ≃ {C // IsManuellPrime C}`). See A-rev5 above for details.
  - **Cor 4.12** — sublocale form `isSpatialσFrame_quotient_iff` in
    `LocaleLean/Congruence/SpatialSublocale.lean` (uses `clearCongr_le_iff_isSaturated`).
  - **Cor 4.13** — sublocale form `all_quotients_isSpatial_iff` in
    `LocaleLean/Congruence/SpatialAll.lean`. Easy direction of `𝔠L`-form
    (`IsSpatialσFrame 𝔠L → IsSpatialσFrame α`) landed as
    `isSpatialσFrame_of_isSpatialσFrame_congruenceFrame`. Full `𝔠L`-form iff
    `IsSpatialσFrame 𝔠L ↔ ∀ Y, IsSpatialσFrame Y.Quotient` is deferred:
    forward direction needs spatial-of-σ-frame-quotient (not automatic),
    converse needs an "every σ-ideal is sInf of primes" Krull-style extension
    of `IsSpatialσFrame.iff_forall_prime_iff` to non-principal ideals.
  - 🚧 **Thm 4.15** (`ΩΣ(L/C) ≅ L/σ(C)`). σ-frame-side spatial reflection
    σ landed in `LocaleLean/Congruence/SpatialReflection.lean`:
    `spatialReflection C := sSup (clearCongrPrimesBelow C)` with
    `spatialReflection_le`, `spatialReflection_mono`,
    `spatialReflection_idempotent`,
    `isSpatialσFrame_spatialReflection_quotient`,
    `le_spatialReflection_of_isSpatial` (universal property),
    `spatialReflection_eq_iSup_spatial`,
    `isSpatialσFrame_quotient_iff_spatialReflection_eq`.
    Remaining: identify `ΩΣ(C.Quotient) ≅ (spatialReflection C).Quotient`
    by linking Manuell's Σ functor to the universal property — needs
    `KSpace.Opens (Sigma.toKSpace F)` to be characterized as the spatial
    reflection of `F` (general σ-frame fact, follow-up).
- 🚧 §4.2 σ-Lindelöfication (Thm 4.21). Done: Lemma 4.17 forward direction
  (`SigmaFrame/Lindelofification.lean`), `Sublocale.toSigmaSublocale` bridge
  to Mathlib's `Sublocale α` (`SublocaleBridge.lean`).
  *Direct MRS unlock for Simpson §3 Def 3.3 (strongly Lindelöf σ-locales).*

  ### §4.2 next step: Lemma 4.18 (TFAE for hereditary κ-Lindelöf)

  **Statement (TFAE for `α : Order.Frame`):**
  1. `IsLindelof (Sublocale α)ᵒᵈ` (ℂL is κ-Lindelöf as a frame).
  2. `Frame.IsHereditarilyLindelof α` (every quotient frame is Lindelöf).
  3. `Sublocale.toSigmaSublocale` is surjective (every σ-frame congruence is
     a frame congruence; ℂL = ℂ_κL).

  **Sub-tickets needed to fully prove:**

  - ✅ **(A) Open-sublocale frame `↓a`** — `Order.Frame (Set.Iic a)` +
    `restrictHom : FrameHom α (Set.Iic a)` surjective + Lemma 4.17 reverse
    direction + full iff. Landed `679bd12`.

  - ✅ **(B) Product frames** — `Prod.instFrame` from Mathlib (no wrapper
    needed).

  - ✅ **(C) Cor 2.53 — `SigmaSublocale α` dual is σ-Lindelöf.**
    Landed `43405a2`. Direct structural proof (not via Madden iso):
    a cover corresponds to `sInf S` having `True` relation, which
    derives `(⊥, ⊤)`; `GeneratedRelSet.exists_countable` extracts a
    countable witness, which suffices since `⊥ ≡ ⊤` forces every pair
    related (`rel_of_rel_bot_top`).

    **Bonus infrastructure:** `4fa1dca` shipped the Madden Prop 5.1
    half-bijection `idealToCong ∘ congToIdeal = id` on its own — still
    useful for Thm 2.51 / Lemma 4.19.

    Core lemma `Frame.IsLindelof (SigmaIdeal L)` at `3600c33`.

  - ✅ **(D) Surjectivity hypothesis (3) as a definition** —
    `IsℂL_eq_ℂκL`. Landed `e5b614e`.

  **Assembly of Lemma 4.18:**

  - ✅ **3 ⇒ 1** — `isLindelof_sublocale_dual_of_IsℂL_eq_ℂκL` at `e7a473a`.
    Infrastructure: `Sublocale.toSigmaSublocale` is mono + injective;
    given hypothesis 3 (surjective), it's an `OrderIso`, and Lindelöf
    transports via `OrderIso.dual` + `map_sSup` from (C).

  - ✅ **1 ⇒ 2** — `isHereditarilyLindelof_of_isLindelof_sublocale_dual`.
    Infrastructure: `Nucleus.closed a := x ↦ a ⊔ x` and
    `Nucleus.open a := x ↦ a ⇨ x` in `LocaleLean/SublocaleBridge/ClosedOpen.lean`,
    complementary in `Nucleus α` (pointwise meet = id; sup = ⊤ via nucleus
    idempotency); `closed` is an injective sSup-preserving order embedding.
    Transport via `(Sublocale α)ᵒᵈ ≃o Nucleus α`.

  - ✅ **2 ⇒ 3** — `isℂL_eq_ℂκL_of_isHereditarilyLindelof` in
    `LocaleLean/SublocaleBridge/Manuell418_23.lean`. Three-stage proof:
    (a) under HL, σ-cong Y is closed under arbitrary sSup (Lindelöf applied
    twice, to fst and snd projections, + σSup_congr on a countable subcover);
    (b) the nucleus `n_Y(x) := sSup {y | Y.rel y x}` is well-defined
    (inflationary/monotone/idempotent/preserves binary meets); (c) the
    induced sublocale recovers Y via `nucleusIsoSublocale`.

  - ✅ **TFAE packaging** — `Manuell_4_18_TFAE` using Mathlib's `tfae_finish`.

  **Subsequent §4.2 results (after 4.18):**
  - Lemma 4.19 (`h : ℂ_κL → ℂL` is a dense surjection — biframe
    Lindelöfication).
  - Thm 4.21 (universal biframe compactification).
  - Lemma 4.24 (complemented elements of `ℂ_{ℵ₀}L` ↔ finitely generated
    congruences).
  - Lemma 4.27 (cozero of `ℂ_{ℵ₁}L` ↔ countably generated congruences).
  - Lemma 4.28 (universal Lindelöfication characterization).
- ⛔ §4.3 κ-coherent frames, Thm 4.36. Needs §1.8.

### Sequential execution order (no jumping)

The rule: each step's prerequisites are all ✅. No branching to chase a
"shiny" later result.

1. **§1.5 `ℌ_κ L` as σ-frame** — `SigmaIdeal α : SigmaFrame`, `principal`
   as `α →σ ℌ_κ α`, free-σ-frame-on-meet-semilattice characterization.
2. **§1.3 right adjoints** — `SigmaFrameHom.rightAdjoint` and Galois
   connection lemmas; pseudocomplements where they exist.
3. **§1.4 points + 𝟚** — define 𝟚, show `Hom(L, 𝟚) ↔ prime σ-ideals`,
   build `ΣL` as a κ-space, `Ω`, `σ_L`. Just enough for §4.1 needs.
4. **§2.1–2.4 retrofit** — port the general/lattice/frame congruence
   exposition; make sure our `SigmaSublocale` story matches paper notation.
5. **§2.5 gap: Lemma 2.16** — binary join with arbitrary congruence.
6. **§2.5 gap: Lemma 2.27 + Cor 2.28, 2.30** — quotient by `∇_[a]`.
7. **§2.6 fill: Cor 2.37** — `∂_I` via Heyting arrow (uses §1.3).
8. **§2.7 cleanup: cℓ on 𝔠L, ∂_I as element of 𝔠L** — uses §1.3 + §1.5.
9. **§2.7 finish: Prop 2.56, Lemma 2.57, Cor 2.58**.
10. **§2.8 finish: Lemma 2.59 + tower stabilization**.
11. **§4.1 finish: Lemma 4.9, Cor 4.12, 4.13, Thm 4.15** — uses §1.4, §2.7
    cleanup.
12. **§1.2 + §1.6 + §1.7** — regularity, Lindelöf, cozero (background for §4.2).
13. **§4.2 σ-Lindelöfication** — Lemma 4.18, 4.24, 4.27, Thm 4.21.
14. **§2.9 + §2.10** — clear/Boolean congruence frames (full-frame setting).
15. **§1.9 biframes + §3** — separate substantial project.
16. **§1.8 + §4.3 κ-coherent** — final polish.

### Realistic scoping

Foundations (1–3): 3–4 sessions.
§2 cleanup (4–10): 4–5 sessions.
§4.1 finish (11): 1–2 sessions.
§4.2 (12–13): 3–4 sessions.
§2.9–2.10 (14): 1–2 sessions.
§3 (15): 5+ sessions.
§4.3 (16): 1–2 sessions.

**Total: ~20 sessions to fully cover Manuell.** First MRS payoff (§4.2
unlocks Simpson §3 strongly Lindelöf) lands around session 12–13 — sooner
than the previous "skip ahead" plan, because we stop redoing patched
infrastructure.

### Discipline rule

When a step's lemma seems doable "without" a listed prerequisite, that
means we're about to define a parallel object (e.g. `clearCongr` in
`SigmaSublocale α` instead of `∂_I` in 𝔠L). Don't. Build the prerequisite
first. The whole point of this rewrite is to stop accumulating shadow
versions of Manuell's vocabulary.

## 10. Constructivization (MRS Section 7, future work)

Simpson notes the paper is classical (ZF+DC) and flags constructivization as future work.
Key issues:
- Weights on opens may not be Dedekind reals; need generalized reals approximated from below by rationals.
- Extending to sublocale lattice needs even more complex real number notion.
- Our formalization preference for constructivity may require addressing these from the start.

**First part done** ([guide](docs/CONSTRUCTIVE.md)). `LocaleLean/Constructive` proves the covering
law, the zero-one law with exits by strategies, Kolmogorov's law for fair coins and the absence of
points without `Classical.choice`, using valuations in dyadic lower reals. The classical covering law
is equivalent to excluded middle, and holds up to a double negation. Exits by one finite set of maps
are equivalent to "partial numbers are bounded", or to LPO for opens given by a list of words
(`UniformExit.lean`, `ListedOpen.lean`, `Prices.lean`).

Quotients of σ-frames are treated in `SplitQuotient.lean`, `Completion.lean` and
`QuotientJoins.lean`. Canonical representatives give joins without choice, for example for random
coins. In general there is a completed quotient with the universal property, and its members are all
classes exactly when a countable form of multiple choice holds. The library itself still uses the
quotient that picks representatives.

Fittedness is treated in `Regular.lean`, `Kripke.lean` and `ListedSpace.lean`. Given countable choice,
the space of coins is fitted exactly when Kripke's schema holds. If only the opens generated by words
are kept, the space and its random part are fitted, and the random part has no points. In
`ListedZeroOne.lean` that space gets Kolmogorov's law without choice, and "stable and not null implies
containing the random part" is equivalent to Markov's principle. `ListedProp.lean` weakens the choice
used for Kripke's schema, and `LineModel.lean` describes a model in which it cannot be dropped.

`Exchangeable.lean` proves the law of Hewitt and Savage without choice, for arbitrary regions stable
under exchanging neighbouring coins. The independence comes from an average over blocks (`Total.lean`).
`Shift.lean` does the same for regions sent into themselves by dropping the first coins.
`Wander.lean` does it for any one-to-one rules that move the first coins far away, such as the
two-sided shift. The near independence comes from a long decreasing chain (`Rounds.lean`).
Zero-one laws pass along proper maps (`Code.lean`), which gives them for coins with bias `a / 2 ^ k`
(`Biased.lean`). Maps that are defined almost everywhere and are proper outside small opens also carry
them (`Almost.lean`), which gives coins with any bias given by its binary digits, such as one third
(`AnyBias.lean`). Every change of finitely many coins is locally a flip, so Kolmogorov's law for these
coins follows from the law of Hewitt and Savage (`FiniteChange.lean`). All of these laws hold with listed
opens, and there the second half is Markov's principle for each action (`ListedLaws.lean`).

`InfiniteExit.lean` carries the zero-one law over to infinite measures, with strategies that start in
a part of bounded measure. `Copies.lean` tests it on copies of a space: the law holds exactly when
every copy is sent to every other one. For coins with a place in `ℤ` it holds with all translations.
With forward translations only it fails, although these maps are ergodic. `Recurrence.lean` states
recurrence in terms of opens, and proves Poincaré's theorem on the whole random part.

`LocalNull.lean` and `GluePrice.lean` find the price of "null on each part of bounded measure means
null". It is finite multiple choice, and for neighbourhoods of measure zero it is countable multiple
choice. The proof takes fair coins for the elements of an unlisted set, and shows that only finitely
many of them can have a large influence (`Influence.lean`).

`Cantor.lean` shows classically that these coins are Cantor space: the opens, the fair law, the random
part and the flips agree. `Fan.lean` shows without choice that opens are determined by their
sequences exactly when the fan theorem holds.

## 11. Pointfree integration on σ-locales (Bernardes 2025)

See [FEATURE_TRACKER.md](FEATURE_TRACKER.md) for current status and dependency order,
and [ROADMAP_INTEGRATION.md](ROADMAP_INTEGRATION.md) for mathematical background.

Arc-level summary:
- **Arc A**: Extended reals `𝔏(ℝ̄)` (parallel to `Reals`, with ±∞).
- **Arc B**: Clopen / complemented σ-sublocales.
- **Arc C**: Simple functions (finite linear combinations of characteristic
  functions of clopens).
- **Arc D**: Countable sup of functions (for MCT, Fatou).
- **Arc E**: Integral operator (simple → nonneg → general via posPart/negPart).
- **Arc F**: Integration theorems (Props 4.1–4.4, Thm 5.4, MCT, Fatou,
  conditional additivity, classical Lebesgue bridge).

The finite milestone B → C → E is implemented, including signed simple integration
and the indefinite nonnegative simple integral as a valuation on the function target.
The general-function and sublocale versions of Thm 5.4 remain beyond that scope.
Current sequencing and architectural choices are tracked in `FEATURE_TRACKER.md`.

Open questions documented in `ROADMAP_INTEGRATION.md`: generalization beyond
`𝒞(L)` target, extension past complemented sublocales, constructivity,
non-additivity phenomenon, Fubini/product measures, L^p spaces,
Radon–Nikodym.
