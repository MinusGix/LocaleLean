/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Tensor

/-!
# Pointfree addition on 𝔏(ℝ)

**Session 3 of the binary-addition arc.** Defines the action of the classical
continuous addition `+ : ℝ × ℝ → ℝ` on rational-interval generators of the
pointfree frame of reals, as a function `addFun : RealGen → Reals ⊗σ Reals`,
and verifies R1, R3, R4 of the Banaschewski–Mulvey relations under the
`FreeσFrame.lift` extension.

The target hom `add : Reals →σ Reals ⊗σ Reals` is **not** constructed in this
session because R2 (overlap-union) requires a rectangle sub-division argument
that deserves its own treatment. See the R2 TODO block at the end of this file.

## Definition

For `(p, q) : ℚ × ℚ` we set
```
addFun (p, q) = ⋁σ over (r, t, s, u) : p < r + s ∧ t + u < q of
                  (gen r t) ⊗' (gen s u)
```
interpreted classically: the preimage `+⁻¹(Ioo p q) = {(x, y) : p < x + y < q}`
is the union of open rectangles `Ioo r t × Ioo s u` whose "tube" lies inside
`(p, q)` (strict condition on endpoints).

## Main definitions

* `Reals.addFun` — the action on generators.

## Main results

* `Reals.addFun_R1` — `addFun` respects the `R1` relation of `Reals`.
* `Reals.addFun_R3` — `addFun` respects `R3` (interpolation).
* `Reals.addFun_R4` — `addFun` respects `R4` (top).

## Auxiliary

* `Reals.tmul_σiSup_left` / `tmul_σiSup_right` — `Tensor.tmul` distributes
  over countable joins in each argument (Encodable-indexed).
-/

universe u v

open TopologicalSpace SigmaFrame
open scoped SigmaFrame

namespace SigmaFrame.Tensor

variable {α β : Type u} [DecidableEq α] [DecidableEq β] [SigmaFrame α] [SigmaFrame β]

/-- `tmul` distributes over `σiSup` on the left. -/
theorem tmul_σiSup_left {ι : Type*} [Encodable ι] (s : ι → α) (b : β) :
    tmul (SigmaCompleteLattice.σiSup s) b =
      SigmaCompleteLattice.σiSup (fun i => tmul (s i) b) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σiSup]
  exact SigmaCompleteLattice.σiSup_inf_eq _ _

/-- `tmul` distributes over `σiSup` on the right. -/
theorem tmul_σiSup_right {ι : Type*} [Encodable ι] (a : α) (s : ι → β) :
    tmul a (SigmaCompleteLattice.σiSup s) =
      SigmaCompleteLattice.σiSup (fun i => tmul a (s i)) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σiSup]
  exact SigmaCompleteLattice.inf_σiSup_eq _ _

end SigmaFrame.Tensor

namespace Reals

/-! ### Action on generators -/

/-- The "tube condition" for a rectangle inside `+⁻¹((p, q))`: the sum of
lower endpoints strictly exceeds `p` and the sum of upper endpoints is
strictly less than `q`. Declared `abbrev` so typeclass resolution can find
the `Decidable` instance via the underlying conjunction of rational
inequalities. -/
abbrev AddCond (pq : RealGen) (rs : RealGen × RealGen) : Prop :=
  pq.1 < rs.1.1 + rs.2.1 ∧ rs.1.2 + rs.2.2 < pq.2

/-- The action of addition on a rational-interval generator:
`(p, q) ↦ ⋁σ (gen r t ⊗' gen s u)` over rectangles with tube-condition. -/
noncomputable def addFun (pq : RealGen) : Reals ⊗σ Reals :=
  SigmaCompleteLattice.σiSup (fun (rs : RealGen × RealGen) =>
    open Classical in
    if AddCond pq rs
    then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
    else ⊥)

/-- Helper: `FreeσFrame.lift addFun` on a unit generator. -/
@[simp] theorem lift_addFun_unit (pq : RealGen) :
    FreeσFrame.lift addFun (FreeσFrame.unit pq) = addFun pq :=
  FreeσFrame.lift_unit _ _

/-! ### R1 (meet)

`addFun (p, q) ⊓ addFun (r, s) = addFun (max p r, min q s)`.

Proof: σ-distributivity gives a joint σiSup over pairs of rectangles; each
product of rectangles collapses via `tmul_inf_tmul` + R1-in-`Reals` to a
single rectangle satisfying the combined condition. -/

private theorem addFun_R1 (p q r s : ℚ) :
    FreeσFrame.lift addFun (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift addFun (formalInterval (max p r) (min q s)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval (max p r) (min q s) =
        FreeσFrame.unit (max p r, min q s) from rfl,
      SigmaFrameHom.map_inf, lift_addFun_unit, lift_addFun_unit,
      lift_addFun_unit]
  -- Goal: addFun (p, q) ⊓ addFun (r, s) = addFun (max p r, min q s)
  apply le_antisymm
  · -- LHS ≤ RHS: distribute meet over σiSup twice, then each product ≤ RHS
    unfold addFun
    rw [SigmaCompleteLattice.σiSup_inf_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro i
    rw [SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro j
    by_cases hi : AddCond (p, q) i
    swap
    · simp [hi]
    by_cases hj : AddCond (r, s) j
    swap
    · simp [hj]
    rw [if_pos hi, if_pos hj]
    -- Now: tmul ⊓ tmul ≤ addFun (max p r, min q s). Use tmul_inf_tmul.
    rw [SigmaFrame.Tensor.tmul_inf_tmul, gen_inf_gen, gen_inf_gen]
    -- Produce (A, B, C, D) satisfying cond(max p r, min q s) at that index.
    set A := max i.1.1 j.1.1
    set B := min i.1.2 j.1.2
    set C := max i.2.1 j.2.1
    set D := min i.2.2 j.2.2
    have hcond : AddCond (max p r, min q s) ((A, B), (C, D)) := by
      refine ⟨?_, ?_⟩
      · -- max p r < A + C
        obtain ⟨h1p, _⟩ := hi
        obtain ⟨h1r, _⟩ := hj
        have hAp : i.1.1 ≤ A := le_max_left _ _
        have hCp : i.2.1 ≤ C := le_max_left _ _
        have hAr : j.1.1 ≤ A := le_max_right _ _
        have hCr : j.2.1 ≤ C := le_max_right _ _
        exact max_lt (h1p.trans_le (add_le_add hAp hCp))
          (h1r.trans_le (add_le_add hAr hCr))
      · -- B + D < min q s
        obtain ⟨_, h2q⟩ := hi
        obtain ⟨_, h2s⟩ := hj
        have hBq : B ≤ i.1.2 := min_le_left _ _
        have hDq : D ≤ i.2.2 := min_le_left _ _
        have hBs : B ≤ j.1.2 := min_le_right _ _
        have hDs : D ≤ j.2.2 := min_le_right _ _
        exact lt_min ((add_le_add hBq hDq).trans_lt h2q)
          ((add_le_add hBs hDs).trans_lt h2s)
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (max p r, min q s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((A, B), (C, D))
    calc SigmaFrame.Tensor.tmul (gen A B) (gen C D)
        = (if AddCond (max p r, min q s) ((A, B), (C, D))
            then SigmaFrame.Tensor.tmul (gen ((A, B), (C, D)).1.1 ((A, B), (C, D)).1.2)
              (gen ((A, B), (C, D)).2.1 ((A, B), (C, D)).2.2)
            else ⊥) := (if_pos hcond).symm
      _ ≤ _ := hle
  · -- RHS ≤ LHS: each term in RHS satisfies both cond(p,q) and cond(r,s), and its
    -- tmul is ≤ the meet of addFun (p, q) and addFun (r, s) via le_σiSup twice.
    unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : AddCond (max p r, min q s) i
    swap
    · simp [hi]
    rw [if_pos hi]
    obtain ⟨h1, h2⟩ := hi
    have h1p : p < i.1.1 + i.2.1 := (le_max_left p r).trans_lt h1
    have h1r : r < i.1.1 + i.2.1 := (le_max_right p r).trans_lt h1
    have h2q : i.1.2 + i.2.2 < q := h2.trans_le (min_le_left q s)
    have h2s : i.1.2 + i.2.2 < s := h2.trans_le (min_le_right q s)
    -- At index i, both addFun (p, q) and addFun (r, s) have tmul term.
    have hp : SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2) ≤
        SigmaCompleteLattice.σiSup (fun rs : RealGen × RealGen =>
          if AddCond (p, q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if AddCond (p, q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) i
      calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
          = (if AddCond (p, q) i
              then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
              else ⊥) := (if_pos ⟨h1p, h2q⟩).symm
        _ ≤ _ := hle
    have hr : SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2) ≤
        SigmaCompleteLattice.σiSup (fun rs : RealGen × RealGen =>
          if AddCond (r, s) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if AddCond (r, s) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) i
      calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
          = (if AddCond (r, s) i
              then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
              else ⊥) := (if_pos ⟨h1r, h2s⟩).symm
        _ ≤ _ := hle
    exact le_inf hp hr

/-! ### R3 (interpolation)

`addFun (p, q) = ⋁σ over (p', q') interpolant of (p, q) of addFun (p', q')`.

Proof: each rectangle with cond(p, q) has `p < r+s` and `t+u < q`, so by
rational density there's an interpolant `(p', q')` with `p < p' < r+s` and
`t+u < q' < q`. The rectangle then fits in `addFun (p', q')`. -/

private theorem addFun_R3 (p q : ℚ) :
    FreeσFrame.lift addFun (formalInterval p q) =
      FreeσFrame.lift addFun
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      lift_addFun_unit, SigmaFrameHom.map_σiSup]
  -- Simplify RHS body
  have hbody : (fun b : RealGen =>
      FreeσFrame.lift addFun (if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
        then FreeσFrame.unit b else (⊥ : FreeσFrame RealGen))) =
      (fun b : RealGen =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
          then addFun b else (⊥ : Reals ⊗σ Reals)) := by
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_addFun_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  rw [hbody]
  apply le_antisymm
  · -- addFun (p, q) ≤ σiSup over (p', q') interpolant of addFun (p', q')
    unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, q) rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨h1, h2⟩ := hcond
    -- tmul is ⊥ if degenerate on either factor; otherwise pick interpolant.
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    -- Non-degenerate: r < t, s < u. Combined with p < r+s, t+u < q, we have p < r+s < t+u < q.
    have hrs_lt_tu : rs.1.1 + rs.2.1 < rs.1.2 + rs.2.2 := add_lt_add hdeg1 hdeg2
    have hp_lt_rstu : p < rs.1.2 + rs.2.2 := h1.trans hrs_lt_tu
    -- Pick p' ∈ (p, rs.1.1 + rs.2.1) and q' ∈ (rs.1.2 + rs.2.2, q).
    obtain ⟨p', hpp', hp'rs⟩ :=
      exists_rat_btwn (by exact_mod_cast h1 : (p : ℝ) < rs.1.1 + rs.2.1)
    obtain ⟨q', htuq', hq'q⟩ :=
      exists_rat_btwn (by exact_mod_cast h2 : ((rs.1.2 + rs.2.2 : ℚ) : ℝ) < q)
    have hp'_lt_rstu_q : p' < rs.1.1 + rs.2.1 := by exact_mod_cast hp'rs
    have htu_lt_q'_q : rs.1.2 + rs.2.2 < q' := by exact_mod_cast htuq'
    have hp_lt_p' : p < p' := by exact_mod_cast hpp'
    have hq'_lt_q : q' < q := by exact_mod_cast hq'q
    have hp'_lt_q' : p' < q' := by
      have := hp'_lt_rstu_q.trans hrs_lt_tu |>.trans htu_lt_q'_q
      exact this
    -- cond(p', q') rs holds
    have hcond' : AddCond (p', q') rs := ⟨hp'_lt_rstu_q, htu_lt_q'_q⟩
    -- tmul at rs ≤ addFun (p', q')
    have htmul_le : SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2) ≤
        addFun (p', q') := by
      unfold addFun
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (r' : RealGen × RealGen) =>
          if AddCond (p', q') r'
          then SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2)
          else ⊥) rs
      calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          = (if AddCond (p', q') rs
              then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
              else ⊥) := (if_pos hcond').symm
        _ ≤ _ := hle
    -- addFun (p', q') ≤ σiSup of interpolants
    have hfun_le : addFun (p', q') ≤ SigmaCompleteLattice.σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then addFun b else (⊥ : Reals ⊗σ Reals)) := by
      have hle := SigmaCompleteLattice.le_σiSup
        (fun b : RealGen =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
            then addFun b else (⊥ : Reals ⊗σ Reals)) (p', q')
      calc addFun (p', q')
          = (if p < (p', q').1 ∧ (p', q').1 < (p', q').2 ∧ (p', q').2 < q
              then addFun (p', q') else (⊥ : Reals ⊗σ Reals)) :=
            (if_pos ⟨hp_lt_p', hp'_lt_q', hq'_lt_q⟩).symm
        _ ≤ _ := hle
    exact htmul_le.trans hfun_le
  · -- σiSup over interpolants of addFun ≤ addFun (p, q)
    apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    swap
    · simp [hb]
    rw [if_pos hb]
    obtain ⟨hpb1, _, hb2q⟩ := hb
    -- addFun (b.1, b.2) ≤ addFun (p, q) because cond(b.1, b.2) ⟹ cond(p, q)
    unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond b rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨h1, h2⟩ := hcond
    have h1p : p < rs.1.1 + rs.2.1 := hpb1.trans h1
    have h2q : rs.1.2 + rs.2.2 < q := h2.trans hb2q
    have hcond' : AddCond (p, q) rs := ⟨h1p, h2q⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (r' : RealGen × RealGen) =>
        if AddCond (p, q) r'
        then SigmaFrame.Tensor.tmul (gen r'.1.1 r'.1.2) (gen r'.2.1 r'.2.2)
        else ⊥) rs
    calc SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        = (if AddCond (p, q) rs
            then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
            else ⊥) := (if_pos hcond').symm
      _ ≤ _ := hle

/-! ### R4 (top)

`⊤ = ⋁σ over (p, q) of addFun (p, q)`.

Proof: we show `⊤ ≤ RHS` by decomposing `⊤ = tmul ⊤ ⊤`, expanding via
R4-in-`Reals` and `tmul_σiSup`, to get a nested σiSup of `tmul (gen ...) (gen ...)`
terms. Each such term fits in `addFun (p, q)` for `p = r+s-1, q = t+u+1`. -/

private theorem addFun_R4 :
    FreeσFrame.lift addFun (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift addFun
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  -- Simplify RHS: σiSup over pq of (lift (unit pq)) = σiSup over pq of addFun pq
  have hbody : (fun pq : RealGen =>
      FreeσFrame.lift addFun (FreeσFrame.unit pq)) =
      (fun pq : RealGen => addFun pq) := by
    funext pq; rw [lift_addFun_unit]
  rw [hbody]
  apply le_antisymm
  · -- ⊤ ≤ σiSup over pq of addFun pq. Each `tmul (gen ab.1 ab.2) (gen cd.1 cd.2)`
    -- is ≤ some addFun term, and σiSup of these equals ⊤.
    -- We chain: ⊤ = tmul ⊤ ⊤ = tmul (σiSup gen) (σiSup gen) = (double σiSup of tmuls).
    have key : (⊤ : Reals ⊗σ Reals) = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
        SigmaCompleteLattice.σiSup (fun cd : RealGen =>
          SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2))) := by
      have h_top_Reals : (⊤ : Reals) = SigmaCompleteLattice.σiSup
          (fun pq : RealGen => gen pq.1 pq.2) := by
        rw [top_eq_σiSup_gen]; rfl
      calc (⊤ : Reals ⊗σ Reals)
          = SigmaFrame.Tensor.tmul (⊤ : Reals) ⊤ := SigmaFrame.Tensor.tmul_top.symm
        _ = SigmaFrame.Tensor.tmul
              (SigmaCompleteLattice.σiSup (fun ab : RealGen => gen ab.1 ab.2))
              (SigmaCompleteLattice.σiSup (fun cd : RealGen => gen cd.1 cd.2)) := by
              rw [← h_top_Reals]
        _ = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
              SigmaFrame.Tensor.tmul (gen ab.1 ab.2)
                (SigmaCompleteLattice.σiSup (fun cd : RealGen => gen cd.1 cd.2))) :=
            SigmaFrame.Tensor.tmul_σiSup_left _ _
        _ = SigmaCompleteLattice.σiSup (fun ab : RealGen =>
              SigmaCompleteLattice.σiSup (fun cd : RealGen =>
                SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2))) := by
              congr 1; funext ab
              exact SigmaFrame.Tensor.tmul_σiSup_right _ _
    rw [key]
    apply SigmaCompleteLattice.σiSup_le
    intro ab
    apply SigmaCompleteLattice.σiSup_le
    intro cd
    -- tmul (gen ab.1 ab.2) (gen cd.1 cd.2) ≤ some addFun pq' ≤ RHS
    set P : ℚ := ab.1 + cd.1 - 1
    set Q : ℚ := ab.2 + cd.2 + 1
    have hcond : AddCond (P, Q) (ab, cd) := by
      refine ⟨?_, ?_⟩
      · change ab.1 + cd.1 - 1 < ab.1 + cd.1; linarith
      · change ab.2 + cd.2 < ab.2 + cd.2 + 1; linarith
    have htmul_le : SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2) ≤
        addFun (P, Q) := by
      unfold addFun
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (rs : RealGen × RealGen) =>
          if AddCond (P, Q) rs
          then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
          else ⊥) (ab, cd)
      calc SigmaFrame.Tensor.tmul (gen ab.1 ab.2) (gen cd.1 cd.2)
          = (if AddCond (P, Q) (ab, cd)
              then SigmaFrame.Tensor.tmul (gen ((ab, cd)).1.1 ((ab, cd)).1.2)
                (gen ((ab, cd)).2.1 ((ab, cd)).2.2)
              else ⊥) := (if_pos hcond).symm
        _ ≤ _ := hle
    have hfun_le : addFun (P, Q) ≤
        SigmaCompleteLattice.σiSup (fun pq : RealGen => addFun pq) :=
      SigmaCompleteLattice.le_σiSup _ (P, Q)
    exact htmul_le.trans hfun_le
  · exact le_top

/-! ### Finite partition of `gen` into overlapping sub-intervals

Key lemma for R2: a strictly increasing chain `a₀ < a₁ < ... < a_{N+2}` of
rationals yields a Finset-sup decomposition
`gen a₀ a_{N+2} = ⋁_{k=0..N} gen aₖ a_{k+2}`.

Consecutive doublets overlap (share the open middle), so R2-in-`Reals`
applies iteratively. Used with arithmetic-progression chains to produce
sub-intervals of arbitrarily small width. -/

/-- Decomposition via overlapping doublets in an arbitrary strict chain. -/
lemma gen_chain_sup (a : ℕ → ℚ) (hmono : StrictMono a) (N : ℕ) :
    (Finset.range (N + 1)).sup (fun k : ℕ => gen (a k) (a (k + 2))) =
      gen (a 0) (a (N + 2)) := by
  induction N with
  | zero =>
    -- `Finset.range 1 = {0}`; sup is the single doublet `gen a₀ a₂`.
    change (Finset.range 1).sup (fun k : ℕ => gen (a k) (a (k + 2))) = gen (a 0) (a 2)
    rw [Finset.range_one]
    simp
  | succ N ih =>
    rw [show N + 1 + 1 = (N + 1) + 1 from rfl, Finset.range_add_one, Finset.sup_insert, ih]
    -- Goal: gen (a (N+1)) (a (N+1+2)) ⊔ gen (a 0) (a (N+2)) = gen (a 0) (a (N+1+2))
    rw [sup_comm]
    -- R2-in-`Reals`: gen (a 0) (a (N+2)) ⊔ gen (a (N+1)) (a (N+3)) = gen (a 0) (a (N+3)).
    -- Conditions: a 0 ≤ a (N+1) < a (N+2) ≤ a (N+3).
    exact gen_sup_gen
      (hmono.monotone (Nat.zero_le _))
      (hmono (Nat.lt_succ_self _))
      (hmono.monotone (Nat.le_succ _))

/-! ### `tmul` distributes over `Finset.sup` in each argument -/

namespace _Helper

variable {α β : Type u} [DecidableEq α] [DecidableEq β] [SigmaFrame α] [SigmaFrame β]

lemma tmul_finset_sup_left {ι : Type*} (s : Finset ι) (f : ι → α) (b : β) :
    SigmaFrame.Tensor.tmul (s.sup f) b =
      s.sup (fun i => SigmaFrame.Tensor.tmul (f i) b) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [SigmaFrame.Tensor.tmul_def, SigmaFrameHom.map_bot]
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sup_cons, SigmaFrame.Tensor.tmul_sup_left, ih]

lemma tmul_finset_sup_right {ι : Type*} (a : α) (s : Finset ι) (f : ι → β) :
    SigmaFrame.Tensor.tmul a (s.sup f) =
      s.sup (fun i => SigmaFrame.Tensor.tmul a (f i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [SigmaFrame.Tensor.tmul_def, SigmaFrameHom.map_bot]
  | cons b s hb ih =>
    rw [Finset.sup_cons, Finset.sup_cons, SigmaFrame.Tensor.tmul_sup_right, ih]

end _Helper

/-! ### R2 (overlap union) — easy direction

The full R2 says `addFun (p, q) ⊔ addFun (r, s) = addFun (p, s)` when
`p ≤ r < q ≤ s`. The easy inclusion `LHS ≤ RHS` is landed here; the hard
inclusion requires the rectangle sub-division argument sketched at the end
of this file and is deferred to session 5. -/

/-- Easy direction of R2: `addFun (p, q) ⊔ addFun (r, s) ≤ addFun (p, s)`
when `p ≤ r` and `q ≤ s`. (The `r < q` strict overlap isn't needed here.) -/
theorem addFun_sup_le_addFun (p q r s : ℚ) (h₁ : p ≤ r) (h₃ : q ≤ s) :
    addFun (p, q) ⊔ addFun (r, s) ≤ addFun (p, s) := by
  apply sup_le
  · unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : AddCond (p, q) i
    swap
    · simp [hi]
    rw [if_pos hi]
    obtain ⟨h1, h2⟩ := hi
    have hi' : AddCond (p, s) i := ⟨h1, h2.trans_le h₃⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (p, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) i
    calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
        = (if AddCond (p, s) i
            then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
            else ⊥) := (if_pos hi').symm
      _ ≤ _ := hle
  · unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro i
    by_cases hi : AddCond (r, s) i
    swap
    · simp [hi]
    rw [if_pos hi]
    obtain ⟨h1, h2⟩ := hi
    have hi' : AddCond (p, s) i := ⟨h₁.trans_lt h1, h2⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (p, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) i
    calc SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
        = (if AddCond (p, s) i
            then SigmaFrame.Tensor.tmul (gen i.1.1 i.1.2) (gen i.2.1 i.2.2)
            else ⊥) := (if_pos hi').symm
      _ ≤ _ := hle

/-! ### R2 hard direction: rectangle subdivision

`addFun (p, s) ≤ addFun (p, q) ⊔ addFun (r, s)` when `p ≤ r < q ≤ s`.

**Helper**: given a non-degenerate rectangle `(r', t') × (s', u')` with
`p < r' + s'` and `t' + u' < s`, we partition both factors into
arithmetic-progression chains fine enough that each sub-rectangle fits
either cond(p, q) or cond(r, s). Used only for the non-Case-A, non-Case-B
branch of the main theorem (where the rectangle straddles the `(r, q)`
diagonal gap), but stated uniformly. -/

private lemma addFun_case_helper (p q r s r' t' s' u' : ℚ)
    (h₂ : r < q) (hPS1 : p < r' + s') (hPS2 : t' + u' < s)
    (hrt : r' < t') (hsu : s' < u') :
    SigmaFrame.Tensor.tmul (gen r' t') (gen s' u') ≤
      addFun (p, q) ⊔ addFun (r, s) := by
  -- Pick N, M big enough that each sub-interval is < (q - r) / 2 wide.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (4 * (t' - r') / (q - r) : ℚ) < N :=
    exists_nat_gt _
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (4 * (u' - s') / (q - r) : ℚ) < M :=
    exists_nat_gt _
  -- Chain points for each factor.
  set x : ℕ → ℚ := fun k => r' + (k : ℚ) * (t' - r') / (N + 2) with hx_def
  set y : ℕ → ℚ := fun l => s' + (l : ℚ) * (u' - s') / (M + 2) with hy_def
  have hqr : (0 : ℚ) < q - r := sub_pos.mpr h₂
  have hrt_pos : (0 : ℚ) < t' - r' := sub_pos.mpr hrt
  have hsu_pos : (0 : ℚ) < u' - s' := sub_pos.mpr hsu
  have hNp : (0 : ℚ) < (N : ℚ) + 2 := by positivity
  have hMp : (0 : ℚ) < (M : ℚ) + 2 := by positivity
  -- Chain is strictly monotone.
  have hx_mono : StrictMono x := by
    intro i j hij
    simp only [hx_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (t' - r') < ((j : ℕ) : ℚ) * (t' - r') :=
      mul_lt_mul_of_pos_right hij' hrt_pos
    have hdiv : ((i : ℕ) : ℚ) * (t' - r') / ((N : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (t' - r') / ((N : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hNp
    linarith
  have hy_mono : StrictMono y := by
    intro i j hij
    simp only [hy_def]
    have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
    have hmul : ((i : ℕ) : ℚ) * (u' - s') < ((j : ℕ) : ℚ) * (u' - s') :=
      mul_lt_mul_of_pos_right hij' hsu_pos
    have hdiv : ((i : ℕ) : ℚ) * (u' - s') / ((M : ℚ) + 2) <
        ((j : ℕ) : ℚ) * (u' - s') / ((M : ℚ) + 2) :=
      div_lt_div_of_pos_right hmul hMp
    linarith
  -- Endpoint values.
  have hx0 : x 0 = r' := by simp [hx_def]
  have hxN : x (N + 2) = t' := by
    simp only [hx_def]
    have hne : ((N : ℚ) + 2) ≠ 0 := hNp.ne'
    push_cast
    field_simp
    ring
  have hy0 : y 0 = s' := by simp [hy_def]
  have hyM : y (M + 2) = u' := by
    simp only [hy_def]
    have hne : ((M : ℚ) + 2) ≠ 0 := hMp.ne'
    push_cast
    field_simp
    ring
  -- Partition via gen_chain_sup.
  have hgen1 : gen r' t' =
      (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
    rw [← hx0, ← hxN]
    exact (gen_chain_sup x hx_mono N).symm
  have hgen2 : gen s' u' =
      (Finset.range (M + 1)).sup (fun l : ℕ => gen (y l) (y (l + 2))) := by
    rw [← hy0, ← hyM]
    exact (gen_chain_sup y hy_mono M).symm
  rw [hgen1, hgen2, _Helper.tmul_finset_sup_left]
  apply Finset.sup_le
  intro k hk
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [_Helper.tmul_finset_sup_right]
  apply Finset.sup_le
  intro l hl
  have hl_le : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  -- Widths of sub-intervals.
  have hxwidth : x (k + 2) - x k = 2 * (t' - r') / ((N : ℚ) + 2) := by
    simp only [hx_def]; push_cast; ring
  have hywidth : y (l + 2) - y l = 2 * (u' - s') / ((M : ℚ) + 2) := by
    simp only [hy_def]; push_cast; ring
  -- Each width < (q - r) / 2.
  have hxbound : x (k + 2) - x k < (q - r) / 2 := by
    rw [hxwidth]
    have hN' : (4 * (t' - r') / (q - r) : ℚ) < (N : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hN'
    rw [div_lt_div_iff₀ hNp (by linarith : (0 : ℚ) < 2)]
    linarith
  have hybound : y (l + 2) - y l < (q - r) / 2 := by
    rw [hywidth]
    have hM' : (4 * (u' - s') / (q - r) : ℚ) < (M : ℚ) + 2 := by linarith
    rw [div_lt_iff₀ hqr] at hM'
    rw [div_lt_div_iff₀ hMp (by linarith : (0 : ℚ) < 2)]
    linarith
  -- Endpoint bounds.
  have hxk_ge : r' ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
  have hyl_ge : s' ≤ y l := hy0 ▸ hy_mono.monotone (Nat.zero_le _)
  have hxk2_le : x (k + 2) ≤ t' := hxN ▸ hx_mono.monotone (by omega)
  have hyl2_le : y (l + 2) ≤ u' := hyM ▸ hy_mono.monotone (by omega)
  -- Automatic parts of conditions.
  have hp_lt : p < x k + y l := hPS1.trans_le (add_le_add hxk_ge hyl_ge)
  have hbd_lt_s : x (k + 2) + y (l + 2) < s :=
    (add_le_add hxk2_le hyl2_le).trans_lt hPS2
  -- Key case split: either x(k+2) + y(l+2) < q, or r < x k + y l.
  have hcase_split : x (k + 2) + y (l + 2) < q ∨ r < x k + y l := by
    by_contra hne
    push_neg at hne
    obtain ⟨hq_le, hle_r⟩ := hne
    have hdiff : (x (k + 2) + y (l + 2)) - (x k + y l)
        = (x (k + 2) - x k) + (y (l + 2) - y l) := by ring
    have hsum_lt : (x (k + 2) - x k) + (y (l + 2) - y l) < q - r := by linarith
    linarith
  rcases hcase_split with hA | hB
  · -- Case A: sub-rect fits cond(p, q).
    apply le_sup_of_le_left
    unfold addFun
    have hcondA : AddCond (p, q) ((x k, x (k + 2)), (y l, y (l + 2))) := ⟨hp_lt, hA⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (p, q) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((x k, x (k + 2)), (y l, y (l + 2)))
    calc SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
        = (if AddCond (p, q) ((x k, x (k + 2)), (y l, y (l + 2)))
            then SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
            else ⊥) := (if_pos hcondA).symm
      _ ≤ _ := hle
  · -- Case B: sub-rect fits cond(r, s).
    apply le_sup_of_le_right
    unfold addFun
    have hcondB : AddCond (r, s) ((x k, x (k + 2)), (y l, y (l + 2))) := ⟨hB, hbd_lt_s⟩
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (rs : RealGen × RealGen) =>
        if AddCond (r, s) rs
        then SigmaFrame.Tensor.tmul (gen rs.1.1 rs.1.2) (gen rs.2.1 rs.2.2)
        else ⊥) ((x k, x (k + 2)), (y l, y (l + 2)))
    calc SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
        = (if AddCond (r, s) ((x k, x (k + 2)), (y l, y (l + 2)))
            then SigmaFrame.Tensor.tmul (gen (x k) (x (k + 2))) (gen (y l) (y (l + 2)))
            else ⊥) := (if_pos hcondB).symm
      _ ≤ _ := hle

/-! ### R2 for `addFun` (overlap-union relation) -/

private theorem addFun_R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift addFun (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift addFun (formalInterval p s) := by
  rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
      show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
      show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
      SigmaFrameHom.map_sup, lift_addFun_unit, lift_addFun_unit, lift_addFun_unit]
  apply le_antisymm
  · exact addFun_sup_le_addFun p q r s h₁ h₃
  · -- Hard direction
    unfold addFun
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : AddCond (p, s) rs
    swap
    · simp [hcond]
    rw [if_pos hcond]
    obtain ⟨hPS1, hPS2⟩ := hcond
    -- Degenerate factors collapse to ⊥.
    by_cases hdeg1 : rs.1.2 ≤ rs.1.1
    · rw [gen_eq_bot_of_ge hdeg1, SigmaFrame.Tensor.tmul_def,
          SigmaFrameHom.map_bot, bot_inf_eq]; exact bot_le
    by_cases hdeg2 : rs.2.2 ≤ rs.2.1
    · rw [gen_eq_bot_of_ge hdeg2, SigmaFrame.Tensor.tmul_def (a := gen rs.1.1 rs.1.2),
          SigmaFrameHom.map_bot, inf_bot_eq]; exact bot_le
    push_neg at hdeg1 hdeg2
    exact addFun_case_helper p q r s rs.1.1 rs.1.2 rs.2.1 rs.2.2
      h₂ hPS1 hPS2 hdeg1 hdeg2

/-! ### Assembling `addFun_respects` and defining `Reals.add` -/

/-- `addFun` respects all four Banaschewski–Mulvey relations. -/
theorem addFun_respects {x y : FreeσFrame RealGen} (h : Reals.relation x y) :
    FreeσFrame.lift addFun x = FreeσFrame.lift addFun y := by
  cases h with
  | R1 p q r s => exact addFun_R1 p q r s
  | R2 p q r s h₁ h₂ h₃ => exact addFun_R2 p q r s h₁ h₂ h₃
  | R3 p q => exact addFun_R3 p q
  | R4 => exact addFun_R4

/-- Pointfree addition on 𝔏(ℝ): the σ-frame hom sending each rational-interval
generator `gen p q` to the σiSup of `gen r t ⊗' gen s u` over rectangles
`(r, t) × (s, u)` with `p < r + s ∧ t + u < q`. Classically this is the
preimage hom of `+ : ℝ × ℝ → ℝ`. -/
noncomputable def add : Reals →σ Reals ⊗σ Reals :=
  Reals.lift addFun addFun_respects

@[simp] theorem add_gen (p q : ℚ) :
    add (gen p q) = addFun (p, q) :=
  Reals.lift_gen addFun addFun_respects p q

end Reals
