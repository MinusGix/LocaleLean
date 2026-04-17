# Next session: Pointfree arithmetic on `Reals` (BM §2)

Goal: define **arithmetic operations** on `Reals` (the pointfree frame
of reals 𝔏(ℝ)) — at minimum **negation** and **addition** — as σ-frame
homs, recovering the classical arithmetic on ℝ via the spatial bridge.

This is the multi-session arc that gives 𝔏(ℝ) its analytic content.
Without it, `Reals` is just "the locale whose points are ℝ", structurally;
with it, 𝔏(ℝ) starts to look like the reals as a mathematical object.

## What "arithmetic" means pointfreely

Classical arithmetic operations on ℝ are continuous maps:

* `neg : ℝ → ℝ`
* `add : ℝ × ℝ → ℝ`
* `mul : ℝ × ℝ → ℝ`

Each induces a σ-frame hom (the preimage map on opens, contravariantly):

* `neg⁻¹ : Reals →σ Reals` — preimage of an open under negation.
* `add⁻¹ : Reals →σ ?` where `?` represents opens of `ℝ × ℝ`.

For unary `neg`, the codomain is just `Reals`. Easy structurally.

For binary `add`, the codomain is "opens of the product locale" =
**tensor product `Reals ⊗ Reals`** of σ-frames. **We do not have this
construction yet.** Two paths around:

### Path A: Negation first (single session)

Just do `neg : Reals →σ Reals`. Concrete and self-contained:

* On generators: `neg (gen p q) = gen (-q) (-p)` (preimage of `(p, q)`
  under `x ↦ -x` is `(-q, -p)`).
* Verify the four B–M relations (R1–R4) under this image.
* Use `Reals.lift` to package as a σ-frame hom.
* Show `neg.comp neg = SigmaFrameHom.id` (involution).
* Bridge: `pointOfReal x ∘ neg = pointOfReal (-x)` (or some variant
  via `pointEquivReal`).

This is one solid session. Validates the lift mechanism on a real
arithmetic operation. Useful in `C(X)` via `pullback neg : C Reals → C Reals`
giving `f ↦ f ∘ neg` (which represents "x ↦ f(-x)" continuous).

### Path B: Addition with a workaround (single–two sessions)

Without σ-frame tensor products, define addition as a hom into
`Opens (ℝ × ℝ)`:

* `addOpens : Reals →σ Opens (ℝ × ℝ)` — defined on generators by
  `gen p q ↦ {(x, y) | p < x + y < q} : Opens (ℝ × ℝ)`.
* Each such preimage is open (it's a tube; the boundary lines `x + y = p`
  and `x + y = q` are excluded).
* Verify R1–R4.
* Bridge: this composes with the classical `Continuous.preimage`-style
  facts to give the right computation.

This is "addition into the spatial product" — sound but awkward, since
the codomain `Opens (ℝ × ℝ)` isn't pointfree. **Mostly useful as a
calibration**: shows that the σ-frame of opens can host the addition
operation, which is the right shape for what tensor products would
later make pointfree.

### Path C: Build σ-frame tensor products first (multi-session)

Define `α ⊗σ β` for σ-frames `α, β` (the universal σ-frame with bilinear
maps from `α × β`). Then `add : Reals →σ Reals ⊗σ Reals`. This is the
"correct" pointfree path but is itself a substantial construction (a
presentation by generators `a ⊗ b` for `a : α, b : β` and bilinearity
relations).

**Recommended scope for next session: Path A (negation) only.**
- Single session, self-contained, sorry-free.
- Establishes the pattern for how arithmetic-via-Reals.lift works.
- Path B / C can come in later sessions; the design choices for those
  benefit from having neg as a worked example.

## Concrete plan for negation (Path A, one session)

1. **New file `LocaleLean/Reals/Neg.lean`.**

2. Define `negFun : RealGen → Reals := fun pq => gen (-pq.2) (-pq.1)`
   (the preimage of the formal interval `(pq.1, pq.2)` under `x ↦ -x`).

3. Verify `negFun` respects the four B–M relations:
   - **R1**: `gen p q ⊓ gen r s = gen (max p r) (min q s)` becomes
     `gen (-q) (-p) ⊓ gen (-s) (-r) = gen (-(min q s)) (-(max p r))`
     after applying `negFun`. Use `R1` for the LHS in `Reals` and check
     `max (-q) (-s) = -(min q s)`, `min (-p) (-r) = -(max p r)`.
   - **R2**: shifting under negation flips order, so `p ≤ r < q ≤ s`
     becomes `-s ≤ -q < -r ≤ -p`. The R2 hypothesis still applies in
     the flipped order.
   - **R3**: interpolation pulls back: `gen p q = σSup` over interpolants
     `(r, s)` with `p < r < s < q`. Negating, `gen (-q) (-p) = σSup` over
     `(-s, -r)` with `-q < -s < -r < -p`, i.e., the same interpolation
     condition for the negated interval. Should be a re-indexing.
   - **R4**: `⊤ = σSup over all (p, q)`. Negating, `⊤ = σSup over (-q, -p)`,
     and reindexing by `(p', q') = (-q, -p)` gives the same family.

4. Define `Reals.neg : Reals →σ Reals := Reals.lift negFun negFun_respects`.

5. Prove key facts:
   - `@[simp] Reals.neg_gen (p q : ℚ) : neg (gen p q) = gen (-q) (-p)`.
   - `Reals.neg_neg : neg.comp neg = SigmaFrameHom.id`. (This uses
     `Reals.hom_ext`! Show both agree on `gen p q`: `neg (neg (gen p q))
     = neg (gen (-q) (-p)) = gen (-(-p)) (-(-q)) = gen p q = id (gen p q)`.)
   - `@[simp] Reals.neg_upperRay (p : ℚ) : neg (upperRay p) = lowerRay (-p)`.
     Proof: `neg (σSup_n (gen p (p+n))) = σSup_n (gen (-(p+n)) (-p))
     = σSup_n (gen (-p - n) (-p)) = lowerRay (-p)`.
   - `@[simp] Reals.neg_lowerRay (q : ℚ) : neg (lowerRay q) = upperRay (-q)`.
   - **Spatiality bridge**: `toOpens.comp neg = (negOpens : Opens ℝ →σ Opens ℝ)
     .comp toOpens`, where `negOpens` is the preimage hom for the classical
     `x ↦ -x`. Use `Reals.hom_ext` to show two homs into `Opens ℝ` agree.

6. **Pullback in C(X)**: `pullback neg : C Reals → C Reals` is the
   substitution `f ↦ f ∘ neg`. For `ofReal x`, `pullback neg (ofReal x) =
   ofReal x` (constants survive any pullback, by `pullback_ofReal`).

## What's already in place that you can lean on

* `Reals.hom_ext` — σ-frame homs from `Reals` agreeing on `gen` are equal.
  Critical for `neg_neg` and any uniqueness argument.
* `Reals.lift_unique` and the underlying `Reals.lift` machinery.
* `Reals.upperRay` / `Reals.lowerRay` and the rays-determine-equality
  lemma (`hom_ext_of_agree_on_rays`).
* `toOpens : Reals →σ Opens ℝ` and spatiality (`toOpens_injective`,
  `realsEquivOpens`).
* `pointOfReal x : Point Reals` and `pointOfReal_gen`/`upperRay`/`lowerRay`
  computation rules.
* `Reals.C` infrastructure with `pullback`, `pullback_ofReal`, etc.

## Conventions to carry into the session

* **Always use `lake build`** (memory: `feedback_lake_build`).
* **Prefer constructive proofs**, but classical is OK where needed
  (e.g., spatiality already uses Heine–Borel).
* **`σmod` notation** for congruences if you're proving relations
  (memory: `feedback_sigma_mod_notation`).
* **`grind` for lattice manipulation** (memory: `feedback_grind_inf`).
* **`change` not `show`** when goal is defeq (linter complains about
  goal-changing `show`).
* **σ-frame hom field access**: use `SigmaFrameHom.map_inf`, `.map_sup`,
  etc. rather than unqualified `map_*` (which may not resolve).

## Optional / follow-up items (likely future sessions)

- **Constants under arithmetic**: `neg.comp ofReal = ofReal ∘ Neg.neg` or
  similar. Ties C(X) constants to negation.
- **Order reversal**: `neg` reverses the analytic order on `C Reals`.
- **Path B (addition into `Opens (ℝ × ℝ)`)** as a mid-step toward true
  pointfree addition.
- **σ-frame tensor products** as their own multi-session arc.

## Scope

Land **`Reals.neg`** sorry-free, plus `neg_neg`, `neg_upperRay`,
`neg_lowerRay`, and the spatiality bridge, in one session. Stretch:
demonstrate `pullback neg` on a concrete `f : C Reals`.
