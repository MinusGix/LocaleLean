/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Inv
import LocaleLean.Reals.MulOps

/-!
# Pointfree multiplicative inverse on `C X`

For nowhere-zero `f : C X`, the pointfree inverse `C.inv f h : C X`
represents the classical `1/f`. Defined as `Reals.lift (fun pq => f (invFun pq))`,
which is a σ-frame hom precisely because the nowhere-zero hypothesis
`h : f Reals.nonzero = ⊤` rescues R4 (the only Banaschewski–Mulvey relation
that `invFun` itself violates).

## Main definitions

* `Reals.C.inv (f : C X) (h : NowhereZero f) : C X` — the pointfree `1/f`.

## Main results

* `Reals.C.inv_gen` — `(C.inv f h)(gen p q) = f (invFun (p, q))`.

## Future work (no-ghost question)

`C.mul f (C.inv f h) = ofReal 1` is the "no-ghost" identity for inverses,
parallel to `f + (-f) = 0` (additive) and `f * 0 = 0` (multiplicative-zero).
Geometric content: for `1 ∈ (p, q)`, the σiSup over `MulCond (p, q)` rectangles
covers ⊤ via tight `(a, b)` intervals around each value of `f`. -/

universe u

open SigmaFrame
open scoped SigmaFrame

namespace Reals

namespace C

variable {X : Type u} [SigmaFrame X]

/-! ### Lift respects relations of `Reals` -/

/-- The composed function `(fun pq => f (invFun pq))` lifted via `FreeσFrame.lift`
equals `f.comp (FreeσFrame.lift invFun)`. Both σ-homs agree on `unit pq`. -/
private lemma lift_invComp_eq_comp (f : Reals →σ X) :
    (FreeσFrame.lift (fun pq => f (invFun pq)) : FreeσFrame RealGen →σ X) =
      f.comp (FreeσFrame.lift invFun) := by
  symm
  apply FreeσFrame.lift_unique
  intro pq
  rw [SigmaFrameHom.comp_apply, FreeσFrame.lift_unit]

/-- `(fun pq => f (invFun pq))` respects R1 (meet). -/
private theorem invFun_comp_R1 (f : Reals →σ X) (p q r s : ℚ) :
    FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval (max p r) (min q s)) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R1 p q r s

/-- `(fun pq => f (invFun pq))` respects R2 (overlap union). -/
private theorem invFun_comp_R2 (f : Reals →σ X) (p q r s : ℚ)
    (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift (fun pq => f (invFun pq)) (formalInterval p s) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R2 p q r s h₁ h₂ h₃

/-- `(fun pq => f (invFun pq))` respects R3 (interpolation). -/
private theorem invFun_comp_R3 (f : Reals →σ X) (p q : ℚ) :
    FreeσFrame.lift (fun pq => f (invFun pq)) (formalInterval p q) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R3 p q

/-- `(fun pq => f (invFun pq))` respects R4 (top), provided `f` is nowhere zero. -/
private theorem invFun_comp_R4 {f : Reals →σ X} (h : NowhereZero f) :
    FreeσFrame.lift (fun pq => f (invFun pq)) (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (SigmaCompleteLattice.σiSup
          (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  -- LHS: ⊤_X. RHS: σiSup over pq of FreeσFrame.lift (...) (unit pq).
  simp_rw [FreeσFrame.lift_unit]
  -- RHS: σiSup over pq of f (invFun pq).
  rw [← SigmaFrameHom.map_σiSup]
  -- RHS: f (σiSup over pq of invFun pq) = f nonzero.
  exact h.symm

/-- All four relations are respected. -/
private theorem invFun_comp_respects {f : Reals →σ X} (h : NowhereZero f) :
    ∀ {x y : FreeσFrame RealGen}, Reals.relation x y →
      FreeσFrame.lift (fun pq => f (invFun pq)) x =
      FreeσFrame.lift (fun pq => f (invFun pq)) y := by
  intro x y hrel
  cases hrel with
  | R1 p q r s => exact invFun_comp_R1 f p q r s
  | R2 p q r s h₁ h₂ h₃ => exact invFun_comp_R2 f p q r s h₁ h₂ h₃
  | R3 p q => exact invFun_comp_R3 f p q
  | R4 => exact invFun_comp_R4 h

/-! ### `C.inv` definition and computation -/

/-- The pointfree multiplicative inverse: for nowhere-zero `f : C X`,
`C.inv f h : C X` represents the classical `1/f`. -/
noncomputable def inv (f : C X) (h : NowhereZero f) : C X :=
  Reals.lift (fun pq => f (invFun pq)) (invFun_comp_respects h)

/-- Computation on a generator: `(C.inv f h)(gen p q) = f (invFun (p, q))`. -/
@[simp] theorem inv_gen (f : C X) (h : NowhereZero f) (p q : ℚ) :
    inv f h (gen p q) = f (invFun (p, q)) :=
  Reals.lift_gen _ _ p q

/-! ### Q.7 — "No-ghost" identity: `f * (1/f) = 1`

For nowhere-zero `f : C X`, `C.mul f (C.inv f h) = ofReal 1`. Parallel to
`f + (-f) = 0` (additive no-ghost) and `f * 0 = 0` (multiplicative-zero).

**Case A (`p < 1 < q`)**: RHS = ⊤. LHS = σiSup rs of `MulCond (p, q) rs` terms.
Use nowhere-zero: `⊤ = f(nonzero) = σiSup (pq, ab) with InvCond pq ab of f(gen ab)`.
For each such `(pq, ab)` (non-degenerate), subdivide `gen ab.1 ab.2` into tight
pieces `gen (x_k) (x_{k+2})` with `x_k = a + k(b-a)/(N+2)`. For each piece, pair
with `(s_k, u_k) := (1/x_{k+2} - ε, 1/x_k + ε)`. `InvCond (s_k, u_k) (x_k, x_{k+2})`
is immediate; `MulCond (p, q) ((x_k, x_{k+2}), (s_k, u_k))` follows from bounding
each of the 4 corner products within `δ := min(1-p, q-1)` of 1 (possible for
large enough `N` and small enough `ε`).

**Case B (`¬(p < 1 < q)`)**: RHS = ⊥. For each LHS term `MulCond (p, q) rs ∧
InvCond rs.2 ab`, the `[rs.1.1, rs.1.2]`-rect and `[ab.1, ab.2]`-rect must have
empty intersection: else some real `c ∈ [rs.1.1, rs.1.2] ∩ [ab.1, ab.2]` with
`c ≠ 0` (by avoid-zero) gives `1/c ∈ [rs.2.1, rs.2.2]` (by InvCond), and MulCond
at `(c, 1/c)` yields `p < 1 < q`, contradicting. So the intersection generator
is `⊥`, collapsing the term. -/

private lemma _sigmaFrameHom_map_finset_sup {α β : Type*}
    [SigmaFrame α] [SigmaFrame β] (φ : α →σ β) (s : Finset ℕ) (g : ℕ → α) :
    φ (s.sup g) = s.sup (fun i => φ (g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [_root_.SigmaFrameHom.map_bot]
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sup_cons, _root_.SigmaFrameHom.map_sup, ih]

set_option maxHeartbeats 1600000 in
-- Extended heartbeats: this proof handles both positive and negative sign cases of
-- the nowhere-zero rectangle inline, each involving a subdivision + 4-corner-bound
-- MulCond verification with many cast-heavy linarith calls.
/-- **Q.7 — No-ghost identity for inverses**: for nowhere-zero `f : C X`, the
pointfree `f * (1/f) = 1`. Classically: `f(x) * (1/f(x)) = 1` pointwise on `X`. -/
theorem mul_inv_eq_ofReal_one (f : C X) (h : NowhereZero f) :
    C.mul f (C.inv f h) = ofReal 1 := by
  classical
  apply Reals.hom_ext
  intro p q
  rw [C.mul_apply_gen]
  by_cases hpq : (p : ℝ) < 1 ∧ (1 : ℝ) < (q : ℝ)
  · -- Case A: p < 1 < q. RHS = ⊤.
    rw [ofReal_gen_of_mem 1 p q hpq]
    refine le_antisymm le_top ?_
    obtain ⟨hp_lt_1_R, h1_lt_q_R⟩ := hpq
    have hp_lt_1 : p < 1 := by exact_mod_cast hp_lt_1_R
    have h1_lt_q : (1 : ℚ) < q := by exact_mod_cast h1_lt_q_R
    set δ : ℚ := min (1 - p) (q - 1) with hδ_def
    have hδ_pos : (0 : ℚ) < δ := lt_min (by linarith) (by linarith)
    have hδ_le_one_sub_p : δ ≤ 1 - p := min_le_left _ _
    have hδ_le_q_sub_one : δ ≤ q - 1 := min_le_right _ _
    -- ⊤ = σiSup pq f(invFun pq) via nowhere-zero.
    calc (⊤ : X)
        = f Reals.nonzero := h.symm
      _ = SigmaCompleteLattice.σiSup (fun pq : RealGen => f (invFun pq)) := by
          change f (SigmaCompleteLattice.σiSup _) = _
          exact SigmaFrameHom.map_σiSup f _
      _ ≤ _ := ?_
    apply SigmaCompleteLattice.σiSup_le
    intro pqIdx
    -- f(invFun pqIdx) = σiSup ab with InvCond pqIdx ab of f(gen ab.1 ab.2).
    have hinv_expand : f (invFun pqIdx) =
        SigmaCompleteLattice.σiSup (fun ab : RealGen =>
          if InvCond pqIdx ab then f (gen ab.1 ab.2) else (⊥ : X)) := by
      unfold invFun
      rw [SigmaFrameHom.map_σiSup]
      congr 1
      funext ab
      by_cases hab : InvCond pqIdx ab
      · rw [if_pos hab, if_pos hab]
      · rw [if_neg hab, if_neg hab, SigmaFrameHom.map_bot]
    rw [hinv_expand]
    apply SigmaCompleteLattice.σiSup_le
    intro ab
    by_cases habCond : InvCond pqIdx ab
    swap
    · rw [if_neg habCond]; exact bot_le
    rw [if_pos habCond]
    obtain ⟨hAvoid, _, _⟩ := habCond
    -- Degeneracy.
    by_cases hdeg : ab.2 ≤ ab.1
    · rw [gen_eq_bot_of_ge hdeg, SigmaFrameHom.map_bot]; exact bot_le
    push_neg at hdeg
    -- Non-degenerate: a < b. Sign case analysis.
    set a := ab.1 with ha_def
    set b := ab.2 with hb_def
    -- Common setup: A_out (lower bound on |x| over piece) and B_out (upper bound).
    rcases hAvoid with hapos | hbneg
    · -- Positive case: 0 < a < b.
      have ha_pos : (0 : ℚ) < a := hapos
      have hb_pos : (0 : ℚ) < b := ha_pos.trans hdeg
      have hba_pos : (0 : ℚ) < b - a := sub_pos.mpr hdeg
      -- Pick N large and ε small.
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (4 * (b - a) / (a * δ) : ℚ) < N := exists_nat_gt _
      have hN2_pos : (0 : ℚ) < (N : ℚ) + 2 := by positivity
      have hN_bound : (2 * (b - a) / ((N : ℚ) + 2)) < a * (δ / 2) := by
        rw [div_lt_iff₀ hN2_pos]
        have h1 : 4 * (b - a) / (a * δ) < (N : ℚ) + 2 := by linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℚ) < a * δ)] at h1
        -- h1 : 4 * (b - a) < ((N : ℚ) + 2) * (a * δ)
        -- goal: 2 * (b - a) < ((N : ℚ) + 2) * (a * (δ / 2))
        linarith
      set ε : ℚ := δ / (4 * b) with hε_def
      have hε_pos : (0 : ℚ) < ε := by rw [hε_def]; positivity
      have hBε_bound : b * ε < δ / 2 := by
        rw [hε_def, show b * (δ / (4 * b)) = δ / 4 by field_simp]
        linarith
      -- Subdivision.
      set x : ℕ → ℚ := fun k => a + k * (b - a) / (N + 2) with hx_def
      have hx_mono : StrictMono x := by
        intro i j hij
        simp only [hx_def]
        have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
        have hmul : ((i : ℕ) : ℚ) * (b - a) < ((j : ℕ) : ℚ) * (b - a) :=
          mul_lt_mul_of_pos_right hij' hba_pos
        have hdiv : ((i : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) <
            ((j : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) :=
          div_lt_div_of_pos_right hmul hN2_pos
        linarith
      have hx0 : x 0 = a := by simp [hx_def]
      have hxN : x (N + 2) = b := by
        simp only [hx_def]; push_cast; field_simp; ring
      have hgen_split :
          gen a b = (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
        rw [← hx0, ← hxN]; exact (gen_chain_sup x hx_mono N).symm
      rw [hgen_split, _sigmaFrameHom_map_finset_sup]
      apply Finset.sup_le
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpiece_lt : x k < x (k + 2) := hx_mono (by omega)
      have hpiece_ge_a : a ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
      have hpiece_le_b : x (k + 2) ≤ b := hxN ▸ hx_mono.monotone (by omega)
      have hpiece_width : x (k + 2) - x k = 2 * (b - a) / ((N : ℚ) + 2) := by
        simp only [hx_def]; push_cast; ring
      -- Piece positive.
      have hxk_pos : (0 : ℚ) < x k := ha_pos.trans_le hpiece_ge_a
      have hxk2_pos : (0 : ℚ) < x (k + 2) := hxk_pos.trans hpiece_lt
      have hxk_le_b : x k ≤ b := hpiece_lt.le.trans hpiece_le_b
      have hxk2_le_b : x (k + 2) ≤ b := hpiece_le_b
      have ha_le_xk2 : a ≤ x (k + 2) := hpiece_ge_a.trans hpiece_lt.le
      -- Width bound: x (k+2) - x k < a * (δ/2).
      have hwidth_bound : x (k + 2) - x k < a * (δ / 2) := by
        rw [hpiece_width]; exact hN_bound
      set s_k : ℚ := 1 / x (k + 2) - ε with hs_def
      set u_k : ℚ := 1 / x k + ε with hu_def
      have hsk_lt_inv : s_k < 1 / x (k + 2) := by rw [hs_def]; linarith
      have hinv_lt_uk : 1 / x k < u_k := by rw [hu_def]; linarith
      -- InvCond.
      have hinvCond : InvCond (s_k, u_k) (x k, x (k + 2)) :=
        ⟨Or.inl hxk_pos, hsk_lt_inv, hinv_lt_uk⟩
      -- gen x_k x_{k+2} ≤ invFun (s_k, u_k).
      have hgen_le_invFun : gen (x k) (x (k + 2)) ≤ invFun (s_k, u_k) := by
        unfold invFun
        have hle := SigmaCompleteLattice.le_σiSup
          (fun ab' : RealGen =>
            if InvCond (s_k, u_k) ab' then gen ab'.1 ab'.2 else (⊥ : Reals))
          (x k, x (k + 2))
        calc gen (x k) (x (k + 2))
            = (if InvCond (s_k, u_k) (x k, x (k + 2))
                then gen (x k, x (k + 2)).1 (x k, x (k + 2)).2
                else (⊥ : Reals)) := (if_pos hinvCond).symm
          _ ≤ _ := hle
      -- f(gen x_k x_{k+2}) ≤ (C.inv f h)(gen s_k u_k).
      have hf_le_inv : f (gen (x k) (x (k + 2))) ≤ (C.inv f h) (gen s_k u_k) := by
        rw [inv_gen]
        exact SigmaFrameHomClass.monotone f hgen_le_invFun
      -- MulCond verification.
      have hmulCond : MulCond (p, q) ((x k, x (k + 2)), (s_k, u_k)) := by
        intro x' y' hx1' hx2' hy1' hy2'
        -- Cast pieces to ℝ.
        have hxk_R : ((x k : ℚ) : ℝ) > 0 := by exact_mod_cast hxk_pos
        have hxk2_R : ((x (k+2) : ℚ) : ℝ) > 0 := by exact_mod_cast hxk2_pos
        have hb_R : ((b : ℚ) : ℝ) > 0 := by exact_mod_cast hb_pos
        have ha_R : ((a : ℚ) : ℝ) > 0 := by exact_mod_cast ha_pos
        have hε_R : ((ε : ℚ) : ℝ) > 0 := by exact_mod_cast hε_pos
        have hδ_R : ((δ : ℚ) : ℝ) > 0 := by exact_mod_cast hδ_pos
        -- 1/x bounds.
        have hxk_ge_a : ((a : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ) := by exact_mod_cast hpiece_ge_a
        have hxk2_ge_a : ((a : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) := by exact_mod_cast ha_le_xk2
        have hxk_le_b_R : ((x k : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by exact_mod_cast hxk_le_b
        have hxk2_le_b_R : ((x (k+2) : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by
          exact_mod_cast hxk2_le_b
        -- Real-valued s_k, u_k.
        have hsk_R : ((s_k : ℚ) : ℝ) = 1/((x (k+2) : ℚ) : ℝ) - ((ε : ℚ) : ℝ) := by
          rw [hs_def]; push_cast; ring
        have huk_R : ((u_k : ℚ) : ℝ) = 1/((x k : ℚ) : ℝ) + ((ε : ℚ) : ℝ) := by
          rw [hu_def]; push_cast; ring
        -- Use min_corners_le_mul and mul_le_max_corners.
        have hmin := min_corners_le_mul ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
          ((s_k : ℚ) : ℝ) ((u_k : ℚ) : ℝ) x' y' hx1' hx2' hy1' hy2'
        have hmax := mul_le_max_corners ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
          ((s_k : ℚ) : ℝ) ((u_k : ℚ) : ℝ) x' y' hx1' hx2' hy1' hy2'
        -- Each of the 4 corners: bound deviation from 1 by (w/a + b*ε).
        -- c1 = x_k * s_k = x_k/x_{k+2} - x_k*ε
        -- c2 = x_k * u_k = 1 + x_k*ε
        -- c3 = x_{k+2} * s_k = 1 - x_{k+2}*ε
        -- c4 = x_{k+2} * u_k = x_{k+2}/x_k + x_{k+2}*ε
        -- All ∈ [1 - (w/a + b*ε), 1 + (w/a + b*ε)] ⊆ (p, q).
        have hwR : ((x (k+2) - x k : ℚ) : ℝ) < ((a : ℚ) : ℝ) * (((δ : ℚ) : ℝ)/2) := by
          have h1 : x (k+2) - x k < a * (δ / 2) := hwidth_bound
          have h2 : ((x (k+2) - x k : ℚ) : ℝ) < ((a * (δ / 2) : ℚ) : ℝ) := by exact_mod_cast h1
          have h3 : ((a * (δ / 2) : ℚ) : ℝ) = ((a : ℚ) : ℝ) * (((δ : ℚ) : ℝ)/2) := by
            push_cast; ring
          linarith
        have hBε_R : ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((δ : ℚ) : ℝ) / 2 := by
          have h1 : b * ε < δ / 2 := hBε_bound
          have h2 : ((b * ε : ℚ) : ℝ) < ((δ / 2 : ℚ) : ℝ) := by exact_mod_cast h1
          have h3 : ((b * ε : ℚ) : ℝ) = ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by push_cast; ring
          have h4 : ((δ / 2 : ℚ) : ℝ) = ((δ : ℚ) : ℝ) / 2 := by push_cast; ring
          linarith
        -- c1 = x_k/x_{k+2} - x_k*ε, bounds.
        have hc1 : ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) =
            ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) - ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hsk_R]; ring
        have hc2 : ((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) =
            1 + ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [huk_R, mul_add, mul_one_div, div_self hxk_R.ne']
        have hc3 : ((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) =
            1 - ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hsk_R, mul_sub, mul_one_div, div_self hxk2_R.ne']
        have hc4 : ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) =
            ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) + ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [huk_R]; ring
        -- Bound on ratios.
        have hratio_1 : 1 - ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ)
            ≤ ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) := by
          have hxk2_ne : ((x (k+2) : ℚ) : ℝ) ≠ 0 := hxk2_R.ne'
          rw [show ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) =
              1 - ((x (k+2) - x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) by
            field_simp; push_cast; ring]
          have h_div_le : ((x (k+2) - x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ)
              ≤ ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) :=
            div_le_div_of_nonneg_left (by
              have : (0 : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
                have : (0 : ℚ) ≤ x (k+2) - x k := by linarith
                exact_mod_cast this
              exact this) ha_R hxk2_ge_a
          linarith
        have hratio_2 : ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ)
            ≤ 1 + ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) := by
          have hxk_ne : ((x k : ℚ) : ℝ) ≠ 0 := hxk_R.ne'
          rw [show ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) =
              1 + ((x (k+2) - x k : ℚ) : ℝ) / ((x k : ℚ) : ℝ) by
            field_simp; push_cast; ring]
          have h_div_le : ((x (k+2) - x k : ℚ) : ℝ) / ((x k : ℚ) : ℝ)
              ≤ ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) :=
            div_le_div_of_nonneg_left (by
              have : (0 : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
                have : (0 : ℚ) ≤ x (k+2) - x k := by linarith
                exact_mod_cast this
              exact this) ha_R hxk_ge_a
          linarith
        -- Total deviation: w/a + b*ε.
        have htot : ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) +
            ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((δ : ℚ) : ℝ) := by
          have h1 : ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) < ((δ : ℚ) : ℝ) / 2 := by
            rw [div_lt_iff₀ ha_R]
            linarith [hwR]
          linarith
        -- Bounds on x_k*ε, x_{k+2}*ε: both in [0, b*ε].
        have hxkε_nn : (0 : ℝ) ≤ ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
          mul_nonneg hxk_R.le hε_R.le
        have hxkε_le_Bε : ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_right hxk_le_b_R hε_R.le
        have hxk2ε_nn : (0 : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
          mul_nonneg hxk2_R.le hε_R.le
        have hxk2ε_le_Bε : ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ)
            ≤ ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_right hxk2_le_b_R hε_R.le
        -- Each corner ≤ 1 + (w/a + b*ε).
        have hc1_ub : ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) ≤ 1 := by
          rw [hc1]
          have : ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) ≤ 1 := by
            rw [div_le_one hxk2_R]; exact_mod_cast hpiece_lt.le
          linarith [hxkε_nn]
        have hc2_ub : ((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) ≤ 1 +
            ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hc2]; linarith [hxkε_le_Bε]
        have hc3_ub : ((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) ≤ 1 := by
          rw [hc3]; linarith [hxk2ε_nn]
        have hc4_ub : ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) ≤ 1 +
            ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) +
            ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hc4]; linarith [hratio_2, hxk2ε_le_Bε]
        -- Each corner ≥ 1 - (w/a + b*ε).
        have hc1_lb : 1 - ((x (k+2) - x k : ℚ) : ℝ) / ((a : ℚ) : ℝ) -
            ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) := by
          rw [hc1]; linarith [hratio_1, hxkε_le_Bε]
        have hc2_lb : 1 ≤ ((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) := by
          rw [hc2]; linarith [hxkε_nn]
        have hc3_lb : 1 - ((b : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) *
            ((s_k : ℚ) : ℝ) := by
          rw [hc3]; linarith [hxk2ε_le_Bε]
        have hc4_lb : 1 ≤ ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) := by
          rw [hc4]
          have : 1 ≤ ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) := by
            rw [le_div_iff₀ hxk_R]; linarith [hpiece_lt.le,
              (by exact_mod_cast hpiece_lt.le : ((x k : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ))]
          linarith [hxk2ε_nn]
        -- hδ_le_one_sub_p gives p ≤ 1 - δ.
        have hpR : ((p : ℚ) : ℝ) ≤ 1 - ((δ : ℚ) : ℝ) := by
          have : ((δ : ℚ) : ℝ) ≤ 1 - ((p : ℚ) : ℝ) := by
            have : ((δ : ℚ) : ℝ) ≤ ((1 - p : ℚ) : ℝ) := by exact_mod_cast hδ_le_one_sub_p
            push_cast at this; exact this
          linarith
        have hqR : 1 + ((δ : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ) := by
          have : ((δ : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ) - 1 := by
            have : ((δ : ℚ) : ℝ) ≤ ((q - 1 : ℚ) : ℝ) := by exact_mod_cast hδ_le_q_sub_one
            push_cast at this; linarith
          linarith
        -- Min > p, Max < q.
        refine ⟨?_, ?_⟩
        · -- p < x' * y'.
          have hmin_gt_p : ((p : ℚ) : ℝ) <
              min (min (((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ)))
                  (min (((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ))) := by
            refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
            · linarith [hc1_lb, htot]
            · linarith [hc2_lb]
            · linarith [hc3_lb, htot]
            · linarith [hc4_lb]
          exact hmin_gt_p.trans_le hmin
        · have hmax_lt_q :
              max (max (((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ)))
                  (max (((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ))) < ((q : ℚ) : ℝ) := by
            refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
            · linarith [hc1_ub]
            · linarith [hc2_ub, htot]
            · linarith [hc3_ub]
            · linarith [hc4_ub, htot]
          exact hmax.trans_lt hmax_lt_q
      -- Assemble: f(gen x_k x_{k+2}) ≤ σiSup term at ((x k, x (k+2)), (s_k, u_k)).
      have hle_sigma := SigmaCompleteLattice.le_σiSup
        (fun rs : RealGen × RealGen =>
          if MulCond (p, q) rs
          then f (gen rs.1.1 rs.1.2) ⊓ (C.inv f h) (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((x k, x (k + 2)), (s_k, u_k))
      calc f (gen (x k) (x (k + 2)))
          = f (gen (x k) (x (k + 2))) ⊓ f (gen (x k) (x (k + 2))) := (inf_idem _).symm
        _ ≤ f (gen (x k) (x (k + 2))) ⊓ (C.inv f h) (gen s_k u_k) :=
            inf_le_inf_left _ hf_le_inv
        _ = (if MulCond (p, q) ((x k, x (k + 2)), (s_k, u_k))
              then f (gen ((x k, x (k + 2)), (s_k, u_k)).1.1
                          ((x k, x (k + 2)), (s_k, u_k)).1.2) ⊓
                   (C.inv f h) (gen ((x k, x (k + 2)), (s_k, u_k)).2.1
                                    ((x k, x (k + 2)), (s_k, u_k)).2.2)
              else (⊥ : X)) := (if_pos hmulCond).symm
        _ ≤ _ := hle_sigma
    · -- Negative case: b < 0.
      have hb_neg : b < 0 := hbneg
      have ha_neg : a < 0 := hdeg.trans hb_neg
      have hba_pos : (0 : ℚ) < b - a := sub_pos.mpr hdeg
      -- Use A := -b > 0, B := -a > 0.
      set A : ℚ := -b with hA_def
      set B : ℚ := -a with hB_def
      have hA_pos : (0 : ℚ) < A := by rw [hA_def]; linarith
      have hB_pos : (0 : ℚ) < B := by rw [hB_def]; linarith
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (4 * (b - a) / (A * δ) : ℚ) < N := exists_nat_gt _
      have hN2_pos : (0 : ℚ) < (N : ℚ) + 2 := by positivity
      have hN_bound : (2 * (b - a) / ((N : ℚ) + 2)) < A * (δ / 2) := by
        rw [div_lt_iff₀ hN2_pos]
        have h1 : 4 * (b - a) / (A * δ) < (N : ℚ) + 2 := by linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℚ) < A * δ)] at h1
        linarith
      set ε : ℚ := δ / (4 * B) with hε_def
      have hε_pos : (0 : ℚ) < ε := by rw [hε_def]; positivity
      have hBε_bound : B * ε < δ / 2 := by
        rw [hε_def, show B * (δ / (4 * B)) = δ / 4 by field_simp]
        linarith
      set x : ℕ → ℚ := fun k => a + k * (b - a) / (N + 2) with hx_def
      have hx_mono : StrictMono x := by
        intro i j hij
        simp only [hx_def]
        have hij' : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast hij
        have hmul : ((i : ℕ) : ℚ) * (b - a) < ((j : ℕ) : ℚ) * (b - a) :=
          mul_lt_mul_of_pos_right hij' hba_pos
        have hdiv : ((i : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) <
            ((j : ℕ) : ℚ) * (b - a) / ((N : ℚ) + 2) :=
          div_lt_div_of_pos_right hmul hN2_pos
        linarith
      have hx0 : x 0 = a := by simp [hx_def]
      have hxN : x (N + 2) = b := by
        simp only [hx_def]; push_cast; field_simp; ring
      have hgen_split :
          gen a b = (Finset.range (N + 1)).sup (fun k : ℕ => gen (x k) (x (k + 2))) := by
        rw [← hx0, ← hxN]; exact (gen_chain_sup x hx_mono N).symm
      rw [hgen_split, _sigmaFrameHom_map_finset_sup]
      apply Finset.sup_le
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpiece_lt : x k < x (k + 2) := hx_mono (by omega)
      have hpiece_ge_a : a ≤ x k := hx0 ▸ hx_mono.monotone (Nat.zero_le _)
      have hpiece_le_b : x (k + 2) ≤ b := hxN ▸ hx_mono.monotone (by omega)
      have hpiece_width : x (k + 2) - x k = 2 * (b - a) / ((N : ℚ) + 2) := by
        simp only [hx_def]; push_cast; ring
      -- Piece negative.
      have hxk2_neg : x (k + 2) < 0 := hpiece_le_b.trans_lt hb_neg
      have hxk_neg : x k < 0 := hpiece_lt.trans hxk2_neg
      have hxk_le_b : x k ≤ b := hpiece_lt.le.trans hpiece_le_b
      have ha_le_xk2 : a ≤ x (k + 2) := hpiece_ge_a.trans hpiece_lt.le
      have hwidth_bound : x (k + 2) - x k < A * (δ / 2) := by
        rw [hpiece_width]; exact hN_bound
      set s_k : ℚ := 1 / x (k + 2) - ε with hs_def
      set u_k : ℚ := 1 / x k + ε with hu_def
      have hsk_lt_inv : s_k < 1 / x (k + 2) := by rw [hs_def]; linarith
      have hinv_lt_uk : 1 / x k < u_k := by rw [hu_def]; linarith
      have hinvCond : InvCond (s_k, u_k) (x k, x (k + 2)) :=
        ⟨Or.inr hxk2_neg, hsk_lt_inv, hinv_lt_uk⟩
      have hgen_le_invFun : gen (x k) (x (k + 2)) ≤ invFun (s_k, u_k) := by
        unfold invFun
        have hle := SigmaCompleteLattice.le_σiSup
          (fun ab' : RealGen =>
            if InvCond (s_k, u_k) ab' then gen ab'.1 ab'.2 else (⊥ : Reals))
          (x k, x (k + 2))
        calc gen (x k) (x (k + 2))
            = (if InvCond (s_k, u_k) (x k, x (k + 2))
                then gen (x k, x (k + 2)).1 (x k, x (k + 2)).2
                else (⊥ : Reals)) := (if_pos hinvCond).symm
          _ ≤ _ := hle
      have hf_le_inv : f (gen (x k) (x (k + 2))) ≤ (C.inv f h) (gen s_k u_k) := by
        rw [inv_gen]
        exact SigmaFrameHomClass.monotone f hgen_le_invFun
      have hmulCond : MulCond (p, q) ((x k, x (k + 2)), (s_k, u_k)) := by
        intro x' y' hx1' hx2' hy1' hy2'
        -- Negative-case casts.
        have hxk_R_neg : ((x k : ℚ) : ℝ) < 0 := by exact_mod_cast hxk_neg
        have hxk2_R_neg : ((x (k+2) : ℚ) : ℝ) < 0 := by exact_mod_cast hxk2_neg
        have hA_R : ((A : ℚ) : ℝ) > 0 := by exact_mod_cast hA_pos
        have hB_R : ((B : ℚ) : ℝ) > 0 := by exact_mod_cast hB_pos
        have hε_R : ((ε : ℚ) : ℝ) > 0 := by exact_mod_cast hε_pos
        have hδ_R : ((δ : ℚ) : ℝ) > 0 := by exact_mod_cast hδ_pos
        have ha_R_neg : ((a : ℚ) : ℝ) < 0 := by exact_mod_cast ha_neg
        have hb_R_neg : ((b : ℚ) : ℝ) < 0 := by exact_mod_cast hb_neg
        have hAR_eq : ((A : ℚ) : ℝ) = -((b : ℚ) : ℝ) := by
          rw [hA_def]; push_cast; ring
        have hBR_eq : ((B : ℚ) : ℝ) = -((a : ℚ) : ℝ) := by
          rw [hB_def]; push_cast; ring
        have hxk_ge_a : ((a : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ) := by exact_mod_cast hpiece_ge_a
        have hxk2_le_b_R : ((x (k+2) : ℚ) : ℝ) ≤ ((b : ℚ) : ℝ) := by
          exact_mod_cast hpiece_le_b
        have hxk_le_xk2 : ((x k : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) := by
          exact_mod_cast hpiece_lt.le
        -- Bound |x k|, |x (k+2)| by B. Since both negative, |x| = -x.
        have habs_xk : -((x k : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by
          rw [hBR_eq]; linarith
        have habs_xk2 : -((x (k+2) : ℚ) : ℝ) ≤ ((B : ℚ) : ℝ) := by
          rw [hBR_eq]; linarith [hxk2_le_b_R]
        -- Lower bound on |x k|, |x (k+2)| by A. -x ≥ A, i.e., x ≤ -A.
        have hxk_le_negA : ((x k : ℚ) : ℝ) ≤ -((A : ℚ) : ℝ) := by
          rw [hAR_eq]; linarith [hxk_le_xk2, hxk2_le_b_R]
        have hxk2_le_negA : ((x (k+2) : ℚ) : ℝ) ≤ -((A : ℚ) : ℝ) := by
          rw [hAR_eq]; linarith [hxk2_le_b_R]
        -- Real s_k, u_k.
        have hsk_R : ((s_k : ℚ) : ℝ) = 1/((x (k+2) : ℚ) : ℝ) - ((ε : ℚ) : ℝ) := by
          rw [hs_def]; push_cast; ring
        have huk_R : ((u_k : ℚ) : ℝ) = 1/((x k : ℚ) : ℝ) + ((ε : ℚ) : ℝ) := by
          rw [hu_def]; push_cast; ring
        have hmin := min_corners_le_mul ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
          ((s_k : ℚ) : ℝ) ((u_k : ℚ) : ℝ) x' y' hx1' hx2' hy1' hy2'
        have hmax := mul_le_max_corners ((x k : ℚ) : ℝ) ((x (k+2) : ℚ) : ℝ)
          ((s_k : ℚ) : ℝ) ((u_k : ℚ) : ℝ) x' y' hx1' hx2' hy1' hy2'
        have hwR : ((x (k+2) - x k : ℚ) : ℝ) < ((A : ℚ) : ℝ) * (((δ : ℚ) : ℝ)/2) := by
          have h1 : x (k+2) - x k < A * (δ / 2) := hwidth_bound
          have h2 : ((x (k+2) - x k : ℚ) : ℝ) < ((A * (δ / 2) : ℚ) : ℝ) := by exact_mod_cast h1
          have h3 : ((A * (δ / 2) : ℚ) : ℝ) = ((A : ℚ) : ℝ) * (((δ : ℚ) : ℝ)/2) := by
            push_cast; ring
          linarith
        have hBε_R : ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((δ : ℚ) : ℝ) / 2 := by
          have h1 : B * ε < δ / 2 := hBε_bound
          have h2 : ((B * ε : ℚ) : ℝ) < ((δ / 2 : ℚ) : ℝ) := by exact_mod_cast h1
          have h3 : ((B * ε : ℚ) : ℝ) = ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by push_cast; ring
          have h4 : ((δ / 2 : ℚ) : ℝ) = ((δ : ℚ) : ℝ) / 2 := by push_cast; ring
          linarith
        -- Corner computations.
        have hc1 : ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) =
            ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) - ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hsk_R]; ring
        have hc2 : ((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) =
            1 + ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [huk_R, mul_add, mul_one_div, div_self hxk_R_neg.ne]
        have hc3 : ((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) =
            1 - ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hsk_R, mul_sub, mul_one_div, div_self hxk2_R_neg.ne]
        have hc4 : ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) =
            ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) + ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [huk_R]; ring
        -- Ratio bounds (negative case).
        -- x_k/x_{k+2} ≥ 1 (both negative, |x_k| ≥ |x_{k+2}|).
        -- x_k/x_{k+2} ≤ 1 + w/A (via width).
        have hratio_1 : ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) ≤
            1 + ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) := by
          have hxk2_ne : ((x (k+2) : ℚ) : ℝ) ≠ 0 := hxk2_R_neg.ne
          rw [show ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) =
              1 - ((x (k+2) - x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) by
            field_simp; push_cast; ring]
          -- x_{k+2} < 0, x_{k+2} ≤ -A, so 1/x_{k+2} ∈ [-1/A, 0). So w/x_{k+2} ∈ [-w/A, 0].
          -- Hence 1 - w/x_{k+2} ∈ [1, 1 + w/A].
          have hw_pos : (0 : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
            have : (0 : ℚ) ≤ x (k+2) - x k := by linarith
            exact_mod_cast this
          have h_div_ge : ((x (k+2) - x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) ≥
              -(((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ)) := by
            have hnegxk2_pos : (0 : ℝ) < -((x (k+2) : ℚ) : ℝ) := by linarith
            have hA_le_negxk2 : ((A : ℚ) : ℝ) ≤ -((x (k+2) : ℚ) : ℝ) := by
              linarith [hxk2_le_negA]
            have step : ((x (k+2) - x k : ℚ) : ℝ) / (-((x (k+2) : ℚ) : ℝ)) ≤
                ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) :=
              div_le_div_of_nonneg_left hw_pos hA_R hA_le_negxk2
            have eq1 : ((x (k+2) - x k : ℚ) : ℝ) / (-((x (k+2) : ℚ) : ℝ)) =
                -(((x (k+2) - x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ)) := by
              rw [div_neg]
            linarith [step, eq1]
          linarith
        have hratio_2 : 1 - ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) ≤
            ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) := by
          have hxk_ne : ((x k : ℚ) : ℝ) ≠ 0 := hxk_R_neg.ne
          rw [show ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) =
              1 + ((x (k+2) - x k : ℚ) : ℝ) / ((x k : ℚ) : ℝ) by
            field_simp; push_cast; ring]
          have hw_pos : (0 : ℝ) ≤ ((x (k+2) - x k : ℚ) : ℝ) := by
            have : (0 : ℚ) ≤ x (k+2) - x k := by linarith
            exact_mod_cast this
          have h_div_ge : ((x (k+2) - x k : ℚ) : ℝ) / ((x k : ℚ) : ℝ) ≥
              -(((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ)) := by
            have hnegxk_pos : (0 : ℝ) < -((x k : ℚ) : ℝ) := by linarith
            have hA_le_negxk : ((A : ℚ) : ℝ) ≤ -((x k : ℚ) : ℝ) := by
              linarith [hxk_le_negA]
            have step : ((x (k+2) - x k : ℚ) : ℝ) / (-((x k : ℚ) : ℝ)) ≤
                ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) :=
              div_le_div_of_nonneg_left hw_pos hA_R hA_le_negxk
            have eq1 : ((x (k+2) - x k : ℚ) : ℝ) / (-((x k : ℚ) : ℝ)) =
                -(((x (k+2) - x k : ℚ) : ℝ) / ((x k : ℚ) : ℝ)) := by
              rw [div_neg]
            linarith [step, eq1]
          linarith
        have htot : ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) +
            ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) < ((δ : ℚ) : ℝ) := by
          have h1 : ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) < ((δ : ℚ) : ℝ) / 2 := by
            rw [div_lt_iff₀ hA_R]; linarith [hwR]
          linarith
        -- x_k*ε and x_{k+2}*ε: both in [-B*ε, 0] (since x_k, x_{k+2} ≤ 0).
        have hxkε_lb : -(((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ)) ≤ ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          nlinarith [habs_xk, hε_R.le, hB_R]
        have hxkε_np : ((x k : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hxk_R_neg.le hε_R.le
        have hxk2ε_lb : -(((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ)) ≤ ((x (k+2) : ℚ) : ℝ) *
            ((ε : ℚ) : ℝ) := by
          nlinarith [habs_xk2, hε_R.le, hB_R]
        have hxk2ε_np : ((x (k+2) : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hxk2_R_neg.le hε_R.le
        -- Bounds on corners.
        have hc1_lb : 1 ≤ ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) := by
          rw [hc1]
          have : 1 ≤ ((x k : ℚ) : ℝ) / ((x (k+2) : ℚ) : ℝ) := by
            rw [le_div_iff_of_neg hxk2_R_neg]
            linarith [hxk_le_xk2]
          linarith [hxkε_np]
        have hc1_ub : ((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) ≤
            1 + ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) +
            ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hc1]; linarith [hratio_1, hxkε_lb]
        have hc2_lb : 1 - ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ ((x k : ℚ) : ℝ) *
            ((u_k : ℚ) : ℝ) := by
          rw [hc2]; linarith [hxkε_lb]
        have hc2_ub : ((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) ≤ 1 := by
          rw [hc2]; linarith [hxkε_np]
        have hc3_lb : 1 ≤ ((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) := by
          rw [hc3]; linarith [hxk2ε_np]
        have hc3_ub : ((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ) ≤
            1 + ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) := by
          rw [hc3]; linarith [hxk2ε_lb]
        have hc4_lb : 1 - ((x (k+2) - x k : ℚ) : ℝ) / ((A : ℚ) : ℝ) -
            ((B : ℚ) : ℝ) * ((ε : ℚ) : ℝ) ≤ ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) := by
          rw [hc4]; linarith [hratio_2, hxk2ε_lb]
        have hc4_ub : ((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ) ≤ 1 := by
          rw [hc4]
          have : ((x (k+2) : ℚ) : ℝ) / ((x k : ℚ) : ℝ) ≤ 1 := by
            rw [div_le_one_of_neg hxk_R_neg]
            linarith [hxk_le_xk2]
          linarith [hxk2ε_np]
        have hpR : ((p : ℚ) : ℝ) ≤ 1 - ((δ : ℚ) : ℝ) := by
          have : ((δ : ℚ) : ℝ) ≤ ((1 - p : ℚ) : ℝ) := by exact_mod_cast hδ_le_one_sub_p
          push_cast at this; linarith
        have hqR : 1 + ((δ : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ) := by
          have : ((δ : ℚ) : ℝ) ≤ ((q - 1 : ℚ) : ℝ) := by exact_mod_cast hδ_le_q_sub_one
          push_cast at this; linarith
        refine ⟨?_, ?_⟩
        · have hmin_gt_p : ((p : ℚ) : ℝ) <
              min (min (((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ)))
                  (min (((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ))) := by
            refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
            · linarith [hc1_lb]
            · linarith [hc2_lb, htot]
            · linarith [hc3_lb]
            · linarith [hc4_lb, htot]
          exact hmin_gt_p.trans_le hmin
        · have hmax_lt_q :
              max (max (((x k : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x k : ℚ) : ℝ) * ((u_k : ℚ) : ℝ)))
                  (max (((x (k+2) : ℚ) : ℝ) * ((s_k : ℚ) : ℝ))
                       (((x (k+2) : ℚ) : ℝ) * ((u_k : ℚ) : ℝ))) < ((q : ℚ) : ℝ) := by
            refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
            · linarith [hc1_ub, htot]
            · linarith [hc2_ub]
            · linarith [hc3_ub, htot]
            · linarith [hc4_ub]
          exact hmax.trans_lt hmax_lt_q
      have hle_sigma := SigmaCompleteLattice.le_σiSup
        (fun rs : RealGen × RealGen =>
          if MulCond (p, q) rs
          then f (gen rs.1.1 rs.1.2) ⊓ (C.inv f h) (gen rs.2.1 rs.2.2)
          else (⊥ : X)) ((x k, x (k + 2)), (s_k, u_k))
      calc f (gen (x k) (x (k + 2)))
          = f (gen (x k) (x (k + 2))) ⊓ f (gen (x k) (x (k + 2))) := (inf_idem _).symm
        _ ≤ f (gen (x k) (x (k + 2))) ⊓ (C.inv f h) (gen s_k u_k) :=
            inf_le_inf_left _ hf_le_inv
        _ = (if MulCond (p, q) ((x k, x (k + 2)), (s_k, u_k))
              then f (gen ((x k, x (k + 2)), (s_k, u_k)).1.1
                          ((x k, x (k + 2)), (s_k, u_k)).1.2) ⊓
                   (C.inv f h) (gen ((x k, x (k + 2)), (s_k, u_k)).2.1
                                    ((x k, x (k + 2)), (s_k, u_k)).2.2)
              else (⊥ : X)) := (if_pos hmulCond).symm
        _ ≤ _ := hle_sigma
  · -- Case B: ¬(p < 1 < q). RHS = ⊥.
    rw [ofReal_gen_of_not_mem 1 p q hpq]
    refine le_antisymm ?_ bot_le
    apply SigmaCompleteLattice.σiSup_le
    intro rs
    by_cases hcond : MulCond (p, q) rs
    swap
    · rw [if_neg hcond]
    rw [if_pos hcond]
    -- Expand (C.inv f h) (gen rs.2.1 rs.2.2) = σiSup ab with InvCond (rs.2) ab of f(gen ab).
    have hinv_expand : (C.inv f h) (gen rs.2.1 rs.2.2) =
        SigmaCompleteLattice.σiSup (fun ab : RealGen =>
          if InvCond (rs.2.1, rs.2.2) ab then f (gen ab.1 ab.2) else (⊥ : X)) := by
      rw [inv_gen]
      unfold invFun
      rw [SigmaFrameHom.map_σiSup]
      congr 1
      funext ab
      by_cases hab : InvCond (rs.2.1, rs.2.2) ab
      · rw [if_pos hab, if_pos hab]
      · rw [if_neg hab, if_neg hab, SigmaFrameHom.map_bot]
    rw [hinv_expand, SigmaCompleteLattice.inf_σiSup_eq]
    apply SigmaCompleteLattice.σiSup_le
    intro ab
    by_cases habCond : InvCond (rs.2.1, rs.2.2) ab
    swap
    · rw [if_neg habCond, inf_bot_eq]
    rw [if_pos habCond]
    -- f(gen rs.1.1 rs.1.2) ⊓ f(gen ab.1 ab.2) = f(gen (max ...) (min ...)).
    rw [← SigmaFrameHom.map_inf, gen_inf_gen]
    set M := max rs.1.1 ab.1 with hM_def
    set m := min rs.1.2 ab.2 with hm_def
    by_cases hdeg : m ≤ M
    · rw [gen_eq_bot_of_ge hdeg, SigmaFrameHom.map_bot]
    push_neg at hdeg
    -- M < m. Pick c = ((M + m) / 2 : ℝ). Show 1 ∈ (p, q), contradicting hpq.
    exfalso
    apply hpq
    set c : ℝ := (((M : ℚ) : ℝ) + ((m : ℚ) : ℝ)) / 2 with hc_def
    have hMm_R : ((M : ℚ) : ℝ) < ((m : ℚ) : ℝ) := by exact_mod_cast hdeg
    have hM_lt_c : ((M : ℚ) : ℝ) < c := by rw [hc_def]; linarith
    have hc_lt_m : c < ((m : ℚ) : ℝ) := by rw [hc_def]; linarith
    have hrs11_le_c : ((rs.1.1 : ℚ) : ℝ) ≤ c := by
      have : ((rs.1.1 : ℚ) : ℝ) ≤ ((M : ℚ) : ℝ) := by
        rw [hM_def, Rat.cast_max]; exact le_max_left _ _
      linarith
    have hc_le_rs12 : c ≤ ((rs.1.2 : ℚ) : ℝ) := by
      have : ((m : ℚ) : ℝ) ≤ ((rs.1.2 : ℚ) : ℝ) := by
        rw [hm_def, Rat.cast_min]; exact min_le_left _ _
      linarith
    have hab1_le_c : ((ab.1 : ℚ) : ℝ) ≤ c := by
      have : ((ab.1 : ℚ) : ℝ) ≤ ((M : ℚ) : ℝ) := by
        rw [hM_def, Rat.cast_max]; exact le_max_right _ _
      linarith
    have hc_le_ab2 : c ≤ ((ab.2 : ℚ) : ℝ) := by
      have : ((m : ℚ) : ℝ) ≤ ((ab.2 : ℚ) : ℝ) := by
        rw [hm_def, Rat.cast_min]; exact min_le_right _ _
      linarith
    obtain ⟨hAvoid, hs_lt, hlt_u⟩ := habCond
    -- Cast InvCond's strict inequalities to ℝ.
    have hs_lt_R : ((rs.2.1 : ℚ) : ℝ) < 1 / ((ab.2 : ℚ) : ℝ) := by
      have : ((rs.2.1 : ℚ) : ℝ) < ((1 / ab.2 : ℚ) : ℝ) := by exact_mod_cast hs_lt
      rw [Rat.cast_div, Rat.cast_one] at this
      exact this
    have hlt_u_R : 1 / ((ab.1 : ℚ) : ℝ) < ((rs.2.2 : ℚ) : ℝ) := by
      have : ((1 / ab.1 : ℚ) : ℝ) < ((rs.2.2 : ℚ) : ℝ) := by exact_mod_cast hlt_u
      rw [Rat.cast_div, Rat.cast_one] at this
      exact this
    -- c ≠ 0, and 1/c ∈ [rs.2.1, rs.2.2].
    have h_bound : ((rs.2.1 : ℚ) : ℝ) ≤ 1 / c ∧ 1 / c ≤ ((rs.2.2 : ℚ) : ℝ) ∧ c ≠ 0 := by
      rcases hAvoid with hapos | hbneg
      · have hab1_pos : (0 : ℝ) < ((ab.1 : ℚ) : ℝ) := by exact_mod_cast hapos
        have hc_pos : (0 : ℝ) < c := hab1_pos.trans_le hab1_le_c
        have hab2_pos : (0 : ℝ) < ((ab.2 : ℚ) : ℝ) := hab1_pos.trans_le (by
          linarith [hab1_le_c, hc_le_ab2])
        have h1 : 1 / ((ab.2 : ℚ) : ℝ) ≤ 1 / c :=
          one_div_le_one_div_of_le hc_pos hc_le_ab2
        have h2 : 1 / c ≤ 1 / ((ab.1 : ℚ) : ℝ) :=
          one_div_le_one_div_of_le hab1_pos hab1_le_c
        refine ⟨?_, ?_, hc_pos.ne'⟩
        · linarith [hs_lt_R, h1]
        · linarith [hlt_u_R, h2]
      · have hab2_neg : ((ab.2 : ℚ) : ℝ) < 0 := by exact_mod_cast hbneg
        have hc_neg : c < 0 := hc_le_ab2.trans_lt hab2_neg
        have hab1_neg : ((ab.1 : ℚ) : ℝ) < 0 := (by
          linarith [hab1_le_c, hc_le_ab2] : ((ab.1 : ℚ) : ℝ) ≤ ((ab.2 : ℚ) : ℝ)).trans_lt hab2_neg
        have h1 : 1 / ((ab.2 : ℚ) : ℝ) ≤ 1 / c := by
          rw [one_div, one_div]
          exact (inv_le_inv_of_neg hab2_neg hc_neg).mpr hc_le_ab2
        have h2 : 1 / c ≤ 1 / ((ab.1 : ℚ) : ℝ) := by
          rw [one_div, one_div]
          exact (inv_le_inv_of_neg hc_neg hab1_neg).mpr hab1_le_c
        refine ⟨?_, ?_, hc_neg.ne⟩
        · linarith [hs_lt_R, h1]
        · linarith [hlt_u_R, h2]
    obtain ⟨hc_inv_lo, hc_inv_hi, hc_ne⟩ := h_bound
    have hcxy := hcond c (1/c) hrs11_le_c hc_le_rs12 hc_inv_lo hc_inv_hi
    rw [mul_one_div, div_self hc_ne] at hcxy
    exact hcxy

/-- Notation form: `f * (C.inv f h) = 1` in `C X`. -/
theorem mul_inv_eq_one (f : C X) (h : NowhereZero f) :
    f * (C.inv f h) = 1 := mul_inv_eq_ofReal_one f h

end C

end Reals
