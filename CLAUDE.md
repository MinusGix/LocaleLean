# LocaleLean

## Project Goal

Formalize Locale theory in Lean 4 (with Mathlib), culminating in a proof of the logic described in *Measure, Randomness, and Sublocales* by Alex Simpson, and likely extending beyond that.

Constructivity is preferred throughout — avoid classical axioms (choice, LEM, propositional extensionality) where possible.

## Reference Texts

- `docs/mrs.pdf` — *Measure, Randomness, and Sublocales* (Alex Simpson). Primary target.
- `docs/StoneSpaces.pdf` — *Stone Spaces* (Peter Johnstone). Classical reference on frames/locales.
- `docs/FramesAndLocales.pdf` — *Frames and Locales* (Picado & Pultr). Modern treatment of pointfree topology.
- `docs/manuell_congruence_frames.pdf` — *Congruence frames of frames and κ-frames* (Graham Manuell). κ-frame congruence theory; proves congruence lattice of κ-frame is a frame (Cor 2.52). Key for `pullback_sup` without fittedness.

## Build

- Lean 4 project managed by Lake.
- Depends on Mathlib (`v4.36.0`).
- Build: `lake build`

## External AI Assistants

- **Codex / ChatGPT**: Good for targeted proof work — critiquing proof strategies, chunking through tedious/painful proofs. Less reliable for overall architecture decisions. ChatGPT research mode is useful for literature overviews of key results.
- **Claude**: Architecture, planning, code structure, broader formalization strategy.

## Roadmap

See `ROADMAP.md` for the full development plan, tracking what needs to be formalized
and in what order, organized by concept area following Simpson's MRS paper structure.

## File Structure

- `LocaleLean/SigmaFrame.lean` — `SigmaCompleteLattice` (σSup), `SigmaFrame` (σ-distributive law)
- `LocaleLean/SigmaFrameHom.lean` — `SigmaFrameHom` (→σ), `SigmaFrameHomClass`, FrameHom bridge
- `LocaleLean/SigmaSublocale.lean` — `SigmaSublocale` (σ-sublocales as congruences), open/closed sublocales, Order.Coframe
- `LocaleLean/PullbackSublocale.lean` — Pullback of σ-sublocales along σ-frame homs (Prop 3.11)
- `LocaleLean/Fitted.lean` — `IsFitted` (Def 4.3, separation property for Theorem 1)
- `LocaleLean/OpenFilter.lean` — `OpenFilter` (filters on σ-frames), neighbourhood filter `neighFilter`
- `LocaleLean/Measure/` — `SigmaValuation`, outer measure, cocontinuity (Sections 2, 5)
- `LocaleLean/Measure/Euclidean.lean` — isometry-invariant Lebesgue measure on all sublocales of ℝⁿ (Example 4.7)
- `LocaleLean/Measure/Vitali.lean` — a Vitali set overlapping a disjoint translate in positive measure
- `LocaleLean/Measure/AlmostEverywhere.lean` — `aeSub μ`, opens up to a.e. equality; equals `Ran(μ)` when `μ` is finite
- `LocaleLean/Measure/VitaliPartition.lean` — disjoint translates whose sublocales share a part of full measure
- `LocaleLean/Measure/ZeroOne.lean` — ergodic iff every invariant sublocale is null or contains `aeSub μ`
- `LocaleLean/Measure/EuclideanZeroOne.lean`, `CircleZeroOne.lean` — the zero-one law for translations of ℝⁿ and `x ↦ nx` on the circle
- `LocaleLean/Measure/PointfreeZeroOne.lean` — the zero-one law on any fitted σ-frame, as an exit condition on opens
- `LocaleLean/Measure/ErgodicExit.lean` — ergodicity of a map as the exit condition
- `LocaleLean/Integration/UniqueZeroOne.lean`, `CoinZeroOne.lean` — unique invariant law gives zero-one; Kolmogorov, Hewitt–Savage and shift laws for regions of the pointless coin space
- `LocaleLean/Measure/BernoulliShift.lean` — Bernoulli shifts are ergodic (Mathlib only)
- `LocaleLean/Integration/TwoErgodicLaws.lean`, `MinimalNotErgodic.lean` — two ergodic laws on one faithful space: minimal but not ergodic
- `LocaleLean/Measure/InfiniteExit.lean` — the exit condition for infinite measures: ergodic and recurrent
- `LocaleLean/Integration/InfiniteRandom.lean` — the random space of an infinite measure; random Euclidean space
- `LocaleLean/Integration/TwoInfiniteLaws.lean` — two laws satisfying the exit condition, finite or infinite, any acting family
- `LocaleLean/Measure/RecurrentChain.lean` — countable Markov chains: trivial invariant sets iff subharmonic functions are constant iff recurrent
- `LocaleLean/Integration/RandomWalk.lean` — the pointless random walk; zero-one law iff minimal iff recurrent; coin walks on ℤ
- `LocaleLean/Measure/ReturnSum.lean`, `Polya.lean` — recurrence iff infinite expected returns; Pólya's theorem for `d` fair coins
- `LocaleLean/Integration/PolyaExit.lean` — the pointless walk satisfies the zero-one law iff `d ≤ 2`
- `LocaleLean/Integration/SimpleWalk.lean` — the same for the nearest-neighbour walk on ℤᵈ, by an explicit subharmonic function
- `LocaleLean/Measure/GeneralChain.lean`, `Integration/GeneralWalk.lean` — chains on uncountable spaces: zero-one iff measurable sets are visited, minimal iff open sets are
- `LocaleLean/Integration/WalkAlong.lean` — recurrent walks along an action: zero-one iff ergodic; back and forth by one map; two incommensurable steps on ℝ
- `LocaleLean/Measure/Energy.lean`, `QuadraticGrowth.lean`, `Integration/WalkGrowth.lean` — subharmonic functions are invariant when balls grow at most quadratically; zero-one iff jointly ergodic
- `LocaleLean/Measure/TightFrame.lean`, `Integration/WalkDimension.lean` — walks on ℝⁿ with finitely many steps: zero-one iff minimal iff the sums are dense and `n ≤ 2`
- `LocaleLean/Measure/MeanEnergy.lean`, `Integration/MeanWalk.lean` — walks on ℝ with any step of finite mean: zero-one iff minimal iff the mean is zero and the support generates a dense group
- `LocaleLean/Measure/LogWeight.lean`, `Covariance.lean`, `PlaneEnergy.lean`, `Integration/PlaneWalk.lean` — walks in the plane with any step of finite second moment: the same criterion, by logarithmic weights; Pearson's random walk
- `LocaleLean/Constructive/` — no `Classical.choice`: covering law, lower-real valuations, zero-one law by exit strategies, Kolmogorov's law, Hewitt–Savage (`Total.lean`, `Exchangeable.lean`), the shift (`Shift.lean`), any rules that move coins far away, such as the two-sided shift (`Pick.lean`, `Rounds.lean`, `Wander.lean`), biased coins by proper maps (`Code.lean`, `Biased.lean`), any bias by maps defined almost everywhere (`Almost.lean`, `AnyBias.lean`), finite changes are locally flips (`FiniteChange.lean`), infinite measures (`InfiniteExit.lean`, `Copies.lean`; Poincaré's recurrence theorem in `Recurrence.lean`; `LocalNull.lean`, `GluePrice.lean` for what gluing null regions costs, by the influence of unlisted coins, `UnlistedCoins.lean`, `Influence.lean`), all these laws with listed opens (`ListedLaws.lean`) and pointless fair coins (`Compare.lean`, `Cantor.lean` and `LineModel.lean` are classical); `Prices.lean`, `UniformExit.lean`, `ListedOpen.lean` give the exact principle behind each classical statement that fails; `SplitQuotient.lean`, `Completion.lean`, `QuotientJoins.lean`: quotients of σ-frames without choice, and what their joins cost; `Regular.lean`, `Kripke.lean`, `ListedSpace.lean`: fittedness is regularity in normal spaces, Kripke's schema for the coin space, and free with listed opens; `ListedProp.lean`, `ListedZeroOne.lean`: listed propositions, the zero-one law with listed opens, its second half is Markov's principle; `Fan.lean`, `Cantor.lean`: the coin space is Cantor space with its measure and random part, at the price of the fan theorem
- `LocaleLean/Integration/Joinings.lean` — joinings of two ergodic systems are the invariant laws of the product of their random spaces; disjoint iff that law is unique
- `LocaleLean/Measure/ErgodicUnique.lean`, `RotationJoining.lean`, `Integration/RotationDisjoint.lean` — ergodic iff uniquely ergodic on the random space; a rotation is disjoint from a system iff the product is ergodic; coins × irrational rotation
- `LocaleLean/Integration/CommonFactor.lean`, `CommonFactorJoining.lean`, `CoinFactor.lean`, `Measure/RelativeProduct.lean` — common factors of two systems as regions of the product; each carries a joining, so disjoint systems have no nontrivial common factor
- `LocaleLean/Measure/Zigzag.lean` — a joining is relatively independent over a common factor iff three steps back and forth have the law of one
- `LocaleLean/Universal/` — universal priors (classical). By domination only: `Budget.lean` (how far a prior can be misled, stakes), `RandomPart.lean` (the random part is the join over all laws of the class, so no machine enters; its points are the worlds learned at a finite price), `Merging.lean` (two universal priors differ by a density and agree in the end). Solomonoff's prior: `Machine.lean` (monotone machines, a universal one from Mathlib's program codes), `Prior.lean` (its law on coin flips dominates every machine's), `Computable.lean` (the points of `Ran(prior)` are the computable sequences, and exactly these have finite total loss), `Traitor.lean` (a malign and a safe universal machine that no earlier test tells apart), `Late.lean` (how much the prior can be misled is read off a program for the world, but every universal prior errs later than any computable bound), `LateTraitor.lean` (two universal machines that part later than any computable bound); ensembles of worlds: `Damage.lean` (stake-weighted loss is at most the largest stake times the price of the ensemble; hidden stakes), `Hijack.lean` (one universal machine that equals the prior until a computable trigger and then predicts any chosen bit, in all worlds at once; every universal prior holds a share for each such attack that does not decay), `Balance.lean` (at a first recognizable moment every universal prior keeps both bits bounded away from 0, and has a universal mirror image with the two bits exchanged; a record in one world shifts the balance), `Compose.lean` (to use a machine from a computable family costs the price of its number), `Price.lean` (at a first recognizable moment a universal prior is lopsided by at most the price of a program for the trigger; this is sharp), `Tolerance.lean` (Solomonoff's prior as a mixture of programs; for any set of simulated worlds, a part `d` of which defects, exactly when the defectors have a share of at least `ε`, by comparing prices)
- `LocaleLean/Measure/ValuationMeasure.lean` — every valuation on opens of a second countable regular space is a Borel measure
- `LocaleLean/SigmaFrame/TensorFitted.lean`, `TensorSpatial.lean` — products of fitted σ-frames are fitted; the pointless product with a locally compact space is the ordinary one
- `LocaleLean/Integration/RandomMeet.lean` — random parts meet iff the measures share a support on some closed set
- `LocaleLean/SigmaSublocale/Invariant.lean` — homeomorphisms acting on sublocales; minimal iff nonempty invariants are dense
- `LocaleLean/SigmaSublocale/OfSet.lean` — the σ-sublocale spanned by a set of points
- `LocaleLean/Random.lean` — `Ran(μ)`, faithfulness, randomness (Section 6)
- `LocaleLean/CantorSpace.lean` — `ofMeasure` bridge, Cantor space measure, singleton zero (Example 6.5)
- `LocaleLean/CantorRandom.lean` — Pointlessness of Ran(λ) on Cantor space (Example 6.5)
- `LocaleLean/SigmaFrame/PresentedRel.lean` — `PresentedRel G R` for `R : FreeσFrame G → FreeσFrame G → Prop`; generalisation of `Presented` to σ-frame-expression relations
- `LocaleLean/Reals.lean` — 𝔏(ℝ), Banaschewski–Mulvey pointfree frame of reals
- `LocaleLean/Reals/ToOpens.lean` — canonical `Reals →σ TopologicalSpace.Opens ℝ` spatialization map
- `LocaleLean/Reals/Point.lean` — `pointOfReal : ℝ → Point Reals` (real numbers ↪ points of 𝔏(ℝ))
- `LocaleLean/Reals/Spatiality.lean` — classical spatiality: `Reals ≃ Opens ℝ`, `Order.Frame Reals` (uses Heine–Borel)

## Key Design Decisions

- **σSup as primitive**: `σSup : (ℕ → α) → α` over arbitrary families, not ascending chains.
  Finite distributivity is derived, not axiomatized.
- **Congruence-based sublocales**: σ-sublocales are congruences on σ-frames (Simpson Def 3.6),
  not nucleus-based (nuclei require Heyting implication which σ-frames lack).
- **ENNReal for measures**: classical `ENNReal` from Mathlib, constructive reals deferred.
- **`map_bot` in SigmaFrameHom**: empty join = ⊥ must be explicitly preserved.

## Conventions

- Prefer constructive proofs.
- Follow Mathlib naming and style conventions where applicable.
- `relaxedAutoImplicit = true` — auto implicits are enabled for cleaner signatures.
- Notation: `⋁σ f` for σSup, `a ≡ b [σmod Y]` for congruence relation.
