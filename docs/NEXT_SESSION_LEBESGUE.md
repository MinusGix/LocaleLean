# Next session: Lebesgue measure on 𝔏(ℝ)

Copy the text below as the starting prompt for a fresh session. Don't keep
anything else in context — the existing project, `CLAUDE.md`, `ROADMAP.md`,
and memory files have everything needed.

---

## Prompt

Goal: Define the Lebesgue σ-valuation on `Reals` (the pointfree frame of
reals) by transporting Mathlib's Lebesgue measure through the spatiality
isomorphism `Reals ≃o TopologicalSpace.Opens ℝ`.

This is the **first non-Cantor worked example** of the MRS measure stack
(`SigmaValuation`, outer-measure, `Ran(μ)`). It validates the whole
`LocaleLean/Measure/` infrastructure on a second concrete case.

## Key existing infrastructure (read these first)

* `LocaleLean/Reals.lean` — the σ-frame `Reals` with R1–R4.
* `LocaleLean/Reals/Spatiality.lean` — `realsEquivOpens : Reals ≃o
  TopologicalSpace.Opens ℝ`, `toOpens`, `ofOpen`, `Order.Frame Reals`
  instance.
* `LocaleLean/Measure/SigmaValuation.lean` — the `SigmaValuation α`
  structure (four fields: `map_bot'`, `monotone'`, `modular'`,
  `σcontinuous'`). Read this carefully — your `lebesgue : SigmaValuation
  Reals` needs to provide exactly those four.
* `LocaleLean/CantorSpace.lean` — the existing Cantor worked example, as a
  template.
* `docs/mrs.pdf` Section 2 — Simpson's definition of σ-continuous valuation.

## Concrete plan (approximate, adjust as you go)

1. **New file `LocaleLean/Reals/Lebesgue.lean`.**

2. Define `Reals.lebesgue : SigmaValuation Reals` via
   `fun a => MeasureTheory.volume ((toOpens a : TopologicalSpace.Opens ℝ) :
   Set ℝ)`. All four SigmaValuation laws follow from properties of
   Mathlib's `MeasureTheory.volume` on ℝ, transported through the fact that
   `toOpens` is a σ-frame hom (so preserves `⊥`, `⊓`, `⊔`, `σSup` as
   set-theoretic operations on the underlying `Set ℝ`).

   Specifically:
   - **`map_bot'`**: `toOpens ⊥ = ⊥ = ∅` (as Opens), `volume ∅ = 0`.
   - **`monotone'`**: `a ≤ b ⟹ toOpens a ≤ toOpens b` (σ-frame-hom
     monotonicity) ⟹ `(toOpens a : Set ℝ) ⊆ (toOpens b : Set ℝ)` ⟹
     `volume` is monotone on sets.
   - **`modular'`**: `μ a + μ b = μ (a ⊔ b) + μ (a ⊓ b)`. Translate to
     Opens via `map_sup`, `map_inf`. Use `MeasureTheory.measure_union_add_inter`
     (or similar — Mathlib name may vary; search for the inclusion-exclusion
     statement on ENNReal-valued measures).
   - **`σcontinuous'`**: for ascending `f : ℕ → Reals`, `μ (σSup f) =
     ⨆ i, μ (f i)`. Translate via `map_σSup` to a measure of an ascending
     union of opens. Use `MeasureTheory.tendsto_measure_iUnion_atTop` or
     its σ-additivity cousin. (ℕ-indexed ascending sequence of measurable
     sets → measure of union is sup.)

3. **Non-trivial subtleties to watch:**
   - `ℝ≥0∞` arithmetic: ∞ values are fine for `modular` (both sides can be
     ∞ and equal), but if you subtract anywhere, watch truncation — see
     memory note `feedback_ennreal_tsub.md`.
   - `volume` on ℝ is Mathlib's `MeasureTheory.volume : Measure ℝ`. Import
     `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`.
   - `Reals` is a frame now (not just σ-frame), so it has arbitrary `sSup`.
     Make sure you're using the σ-frame `σSup` (countable) for
     `σcontinuous'`, which is `Nat.rec` over the instance chain.

4. **Optional/likely-one-more-session after landing (2):**
   - `Reals.lebesgue_gen : Reals.lebesgue (gen p q) = .ofReal (q - p)` when
     `p < q`, else 0. Direct calculation from `toOpens (gen p q) =
     intervalOpens p q` + `MeasureTheory.volume (Ioo (↑p) (↑q)) = (q - p)`
     (with appropriate cast).
   - `IsSigmaFiniteValuation Reals.lebesgue` — ℝ is σ-finite (cover by
     bounded intervals). Might need the `Reals.frame` ordering.
   - Apply `outerFilter` / `outerSub` from the measure stack to get
     `μ*` on `SigmaSublocale Reals` "for free".

## Conventions / gotchas to carry into the session

* `lake build` always (not `lake env lean`). See memory.
* σ-frame homs: use `SigmaFrameHom.map_*` (not unqualified `map_*`) — there
  are typeclass resolution issues on `map_bot` / `map_sup` etc. because
  `SigmaFrameHom` isn't a `BotHomClass` instance at Mathlib's level. See the
  recent `Reals/Spatiality.lean` for examples.
* Strong basis decomposition and the OrderIso are your friends for
  interpolating between Reals-level and Opens-level statements.
* If Mathlib lemma name guesses don't resolve, grep the installed
  `.lake/packages/mathlib/Mathlib/MeasureTheory/` tree.

Scope: land `Reals.lebesgue : SigmaValuation Reals` sorry-free in one
session. The optional items above are natural followups but can wait.

---

## Token cost note

Previous session landed spatiality + Frame structure and did several
polish rounds — context grew substantially. Start fresh; don't import any
prior conversation context beyond what's in the repo and memory files.
