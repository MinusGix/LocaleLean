# Next session: classical bridge, commutativity, and C(X) addition

**Starting state (2026-04-17, commit `c58186a`):** `Reals.add :
Reals →σ Reals ⊗σ Reals` is a defined σ-frame hom, sorry-free, in
`LocaleLean/Reals/Add.lean`. The binary-addition arc (sessions 1–5) has
landed.

* `add_gen` gives `add (gen p q) = addFun (p, q)`.
* `addFun (p, q) = ⋁σ over (r, t, s, u) : p < r+s ∧ t+u < q of
  (gen r t) ⊗' (gen s u)`.
* `toOpensProd : Reals ⊗σ Reals →σ Opens (ℝ × ℝ)` exists (session 2) but
  isn't yet proved to match `add` via the classical preimage of `+`.

**Session 6 goal: three validations + one new API.**

## 1. Classical-bridge compatibility (short, essential)

Currently `add` is defined by a pointfree σiSup of rectangles. Validate it
against the classical preimage `+⁻¹ : Opens ℝ → Opens (ℝ × ℝ)`.

### Deliverables

* `Reals.continuousAdd : C(ℝ × ℝ, ℝ) := ⟨fun p => p.1 + p.2, continuous_add⟩`.
* `Reals.addOpens : Opens ℝ →σ Opens (ℝ × ℝ) := SigmaFrameHom.ofFrameHom
  (Opens.comap continuousAdd)`.
* `Reals.addClassical : Reals →σ Opens (ℝ × ℝ) := addOpens.comp toOpens` —
  the classical preimage hom, computed directly on generators as
  `{(x, y) : p < x + y < q}`.
* **Headline theorem `Reals.toOpensProd_comp_add`:**
  ```
  toOpensProd.comp add = addClassical
  ```
  Proof: `Reals.hom_ext` reduces to equality on `gen p q`. The LHS applied
  to `gen p q` becomes `toOpensProd (addFun (p, q))`, which expands via
  `SigmaFrameHom.map_σiSup` and `toOpensProd_tmul_gen_coe` to the σiSup of
  rectangles `Ioo r t ×ˢ Ioo s u` with cond(p, q). The RHS applied to
  `gen p q` is `+⁻¹(Ioo p q) = {(x, y) : p < x + y < q}`. Show equality of
  these sets in `Opens (ℝ × ℝ)`: one direction is monotonicity of `+⁻¹`
  (each rectangle with cond lies in the tube), the other uses rational
  density (any point (x, y) with p < x+y < q has rationals r < x < t, s < y < u
  with p < r+s and t+u < q).

**Why important:** this is the sanity check that our pointfree `add`
actually computes "preimage under classical addition" when spatialized.
Without it, `add` is just "some σ-frame hom we built"; with it, it's
genuinely the pointfree version of `+`.

## 2. Commutativity via `swap` (short)

### Deliverables

* `SigmaFrame.Tensor.swap : α ⊗σ β →σ β ⊗σ α := Tensor.lift inr inl`.
* `SigmaFrame.Tensor.swap_inl`, `swap_inr` simp lemmas.
* `SigmaFrame.Tensor.swap_comp_swap : swap.comp swap = id`.
* `SigmaFrame.Tensor.swap_tmul : swap (tmul a b) = tmul b a`.
* **Headline `Reals.swap_comp_add`:**
  ```
  (SigmaFrame.Tensor.swap : Reals ⊗σ Reals →σ Reals ⊗σ Reals).comp add = add
  ```
  Proof: `Reals.hom_ext` on `gen p q`. Both sides compute to a σiSup over
  rectangles; the condition `p < r + s ∧ t + u < q` is symmetric in the
  two factors, so the swap simply reindexes the sum. Formally, use
  `SigmaFrameHom.map_σiSup` + `swap_tmul` + reindexing of `σiSup` via the
  bijection `((r, t), (s, u)) ↔ ((s, u), (r, t))` on `RealGen × RealGen`.

**Payoff:** commutativity of `C.add` below becomes a one-liner.

## 3. `C.add` — binary addition on continuous real-valued functions

`C X = Reals →σ X` is the type of pointfree continuous real-valued
functions on the σ-locale presented by `X`. Two such `f, g : C X`
correspond classically to two continuous maps `X → ℝ`, whose pointwise
sum corresponds to `(f + g)(x) = f(x) + g(x)`.

### Definition

Given `f g : C X`, the pair `(f, g)` classically factors
`X → ℝ × ℝ → ℝ` (addition). Pointfreely:

```
C.add : C X → C X → C X
C.add f g := (SigmaFrame.Tensor.lift f g).comp add
```

### Deliverables

* `Reals.C.add` as above.
* `Reals.C.add_apply_gen`: on `gen p q`, compute
  ```
  C.add f g (gen p q) = ⋁σ over (r, t, s, u) : cond(p, q) of
    (f (gen r t) ⊓ g (gen s u))
  ```
  (by pushing `add_gen` + `Tensor.lift_tmul` through `map_σiSup`).
* `Reals.C.add_comm : ∀ f g, C.add f g = C.add g f`. Via
  `swap_comp_add` + `Tensor.lift f g = (Tensor.lift g f).comp swap`
  (extensionality on generators).
* **Constants compatibility `Reals.C.add_ofReal_ofReal`:**
  ```
  C.add (ofReal x) (ofReal y) = (ofReal (x + y) : C X)
  ```
  (for `[Nontrivial X]` or arbitrary X — likely works for any X by
  checking the σiSup reduces to a `propEmbed`-style indicator).
  Proof uses `Reals.hom_ext` + unpacking the σiSup of indicator
  functions: `(f (gen r t) ⊓ g (gen s u))` for `f = ofReal x, g = ofReal y`
  is `⊤` iff `r < x < t ∧ s < y < u`, else `⊥`. The σiSup is `⊤` iff such
  `(r, t, s, u)` exists with cond(p, q), iff `p < x + y < q`, matching
  `ofReal (x + y) (gen p q)`.

## 4. (Optional / stretch) Identity element — `f + ofReal 0 = f`?

Classically `f + 0 = f`. Pointfreely, `C.add f (ofReal 0) = f`? This
requires that `ofReal 0` is the "identity of addition" in the pointfree
sense. May or may not hold as a pointfree identity depending on how the
σiSup collapses. **Expected to be more subtle than commutativity.**
Attempt if time permits; defer otherwise.

## What's NOT in this session

* **Associativity** `(f + g) + h = f + (g + h)` — needs triple tensor
  products `Reals ⊗σ Reals ⊗σ Reals` and associator isomorphisms.
  Substantial; session 7.
* **Multiplication** — similar pattern to addition but needs sign analysis
  (multiplying by negatives reverses ordering). Session 8+.
* **Order structure** `C.add` respecting the analytic order `AnLE`.
  Useful but not essential for this session.
* **Classical iso `Reals ⊗σ Reals ≃ Opens (ℝ × ℝ)`** — would give a
  cleaner argument for the classical bridge, but is a significant
  theorem on its own (Heine-Borel-style surjectivity + injectivity).
  Not required; session 2's `toOpensProd_comp_add = addClassical` is
  the weaker but sufficient validation.

## File layout

**Option A (recommended):** one new file `LocaleLean/Reals/AddOps.lean`
for items 1–3, importing `Reals/Add.lean` and `Reals/Tensor.lean`.

**Option B:** put the classical bridge in `Reals/Tensor.lean` (extending
`toOpensProd` machinery), `swap` in `SigmaFrame/Tensor.lean` (generic),
and `C.add` in `Reals/Continuous.lean` (extending the C(X) API).

Going with Option A keeps the session's work localized. If items grow
naturally into neighboring files, move at commit time.

## Gotchas and conventions to carry in

* `Reals.hom_ext` — σ-frame homs from `Reals` agreeing on `gen p q` are
  equal. This is our main tool for verifying compositions.
* `SigmaFrame.Tensor.hom_ext` — σ-frame homs out of `α ⊗σ β` determined
  by action on `inl a` and `inr b`.
* `SigmaFrame.Tensor.lift_inl`, `lift_inr`, `lift_tmul` — the computation
  rules for lifting.
* For σiSup reindexing via a bijection on an Encodable type:
  use `SigmaCompleteLattice.σiSup_le` + `le_σiSup` on both sides, with the
  bijection witness. No general "reindex" lemma has been built.
* **Always `lake build`** (memory: `feedback_lake_build`). Never `lake
  env lean` (has scoping issues).
* For σ-distributivity involving σiSup: `SigmaCompleteLattice.σiSup_inf_eq`,
  `inf_σiSup_eq`, `SigmaFrame.σSup_inf_eq`, `inf_σSup_eq`.
* For `DecidableEq Reals`: already in `Reals/Tensor.lean` as
  `noncomputable instance := Classical.decEq _`.
* `mul_lt_mul_right` triggers `MulLeftStrictMono` search and fails; use
  `mul_lt_mul_of_pos_right` directly.
* After `simp only [hx_def]` for a `set x := ... with hx_def`, the `x`
  gets replaced by the lambda; beta-reduces with numeric args via
  Nat.cast_zero etc.

## Scope

Items **1, 2, 3** are the required deliverables. Item 4 is a stretch.
Estimated: a single productive session for the required items.

Files touched:
* **New:** `LocaleLean/Reals/AddOps.lean` (recommended).
* Or **modified:** `Reals/Tensor.lean`, `SigmaFrame/Tensor.lean`,
  `Reals/Continuous.lean` (if option B).
