/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.UniformPrice

/-! # Finite separation of the cuts of a real

On a patch, uniform continuity for the finite observations amounts
to boundedness and separation of each pair of strict upper cuts
by a finite observation. The finite partitions need not generate
the observable opens.
-/

namespace LocaleLean.Integration.ObservationFiltration
open SigmaCompleteLattice SigmaValuation Reals
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F : ObservationFiltration μ} {V W A B D E : X} {f : C X}

/-- A finite observation separates A from the exterior of B
on V. The two permitted answers may overlap. -/
def Separates (F : ObservationFiltration μ) (V A B : X) : Prop :=
  ∃ n, ∀ i, (F.atTime n).cell i ⊓ V ≤ B ∨ Disjoint ((F.atTime n).cell i ⊓ V) A

def Resolves (F : ObservationFiltration μ) (V : X) (u : ℚ → X) : Prop :=
  ∀ p q, p < q → F.Separates V (u q) (u p)

theorem Separates.restrict (h : F.Separates V A B) (sub : W ≤ V) : F.Separates W A B := by
  obtain ⟨n, ok⟩ := h
  refine ⟨n, fun i => ?_⟩
  have le := inf_le_inf_left ((F.atTime n).cell i) sub
  exact (ok i).imp (le.trans ·) (fun d => d.mono_left le)

theorem Separates.later {m n : ℕ}
    (h : ∀ i, (F.atTime n).cell i ⊓ V ≤ B ∨ Disjoint ((F.atTime n).cell i ⊓ V) A)
    (l : n ≤ m) (i : (F.atTime m).Index) :
    (F.atTime m).cell i ⊓ V ≤ B ∨ Disjoint ((F.atTime m).cell i ⊓ V) A := by
  obtain ⟨j, sub⟩ := F.refine l i
  have le := inf_le_inf_right V sub
  exact (h j).imp (le.trans ·) (fun d => d.mono_left le)

theorem Separates.inf (u : F.Separates V A B) (v : F.Separates V D E) :
    F.Separates V (A ⊓ D) (B ⊓ E) := by
  obtain ⟨m, a⟩ := u
  obtain ⟨n, d⟩ := v
  refine ⟨max m n, fun i => ?_⟩
  rcases later a (le_max_left m n) i with l | z
  · exact (later d (le_max_right m n) i).imp (le_inf l) fun h => h.mono_right inf_le_right
  exact .inr (z.mono_right inf_le_left)

theorem Separates.sup (u : F.Separates V A B) (v : F.Separates V D E) :
    F.Separates V (A ⊔ D) (B ⊔ E) := by
  obtain ⟨m, a⟩ := u
  obtain ⟨n, d⟩ := v
  refine ⟨max m n, fun i => ?_⟩
  rcases later a (le_max_left m n) i with l | z
  · exact .inl (l.trans le_sup_left)
  exact (later d (le_max_right m n) i).imp (fun h => h.trans le_sup_right) z.sup_right

theorem Separates.of_finite {T : X} (test : F.FiniteTest T) (lo : A ≤ T) (hi : T ≤ B) :
    F.Separates V A B := by
  obtain ⟨n, d⟩ := test
  exact ⟨n, fun i => (d i).imp (fun s => inf_le_left.trans (s.trans hi))
    (fun h => h.mono inf_le_left lo)⟩

theorem UniformOn.resolves (ok : F.UniformOn f V) : F.Resolves V (fun q => f (upperRay q)) := by
  intro p q lt
  have pos : (0 : ℝ) < q - p := sub_pos.mpr (by exact_mod_cast lt)
  obtain ⟨n, bounds⟩ := ok _ pos
  refine ⟨n, fun i => ?_⟩
  obtain ⟨a, b, short, sub⟩ := bounds i
  rcases le_or_gt p a with pa | ap
  · have le := sub.trans (f.monotone (gen_le_gen pa (le_refl b)))
    rw [gen_eq_upperRay_inf_lowerRay, f.map_inf] at le
    exact .inl (le.trans inf_le_left)
  have bq : b ≤ q := by
    have a' : (a : ℝ) < p := by exact_mod_cast ap
    exact_mod_cast (show (b : ℝ) ≤ q by linarith)
  right
  rw [gen_eq_upperRay_inf_lowerRay, f.map_inf] at sub
  exact (disjoint_iff.mpr (show f (upperRay q) ⊓ f (lowerRay b) = ⊥ by
    rw [← f.map_inf, upperRay_inf_lowerRay_of_le bq, f.map_bot])).symm.mono_left
    (sub.trans inf_le_right)

theorem UniformOn.bounded (ok : F.UniformOn f V) :
    ∃ a b, V ≤ f (gen a b) := by
  obtain ⟨n, bounds⟩ := ok 1 one_pos
  choose p q _ sub using bounds
  obtain ⟨a, lower⟩ := Finite.exists_ge p
  obtain ⟨b, upper⟩ := Finite.exists_le q
  refine ⟨a, b, ?_⟩
  conv_lhs => rw [← top_inf_eq V, ← (F.atTime n).cover, Finset.sup_inf_distrib_right]
  exact Finset.sup_le fun i _ => (sub i).trans (f.monotone (gen_le_gen (lower i) (upper i)))

private theorem bisect (ok : F.Resolves V (fun q => f (upperRay q)))
    {a b : ℚ} (le : V ≤ f (gen a b)) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ i, ∃ p q : ℚ,
      (q : ℝ) - (p : ℝ) ≤ (3/4 : ℝ)^k * ((b : ℝ) - a) ∧
      (F.atTime n).cell i ⊓ V ≤ f (gen p q) := by
  induction k generalizing V a b with
  | zero =>
    exact ⟨0, fun _ _ _ => ⟨a, b, by simp, inf_le_right.trans le⟩⟩
  | succ k ih =>
    rcases lt_or_ge a b with lt | bad
    · let l := (3*a + b)/4
      let m := (a + b)/2
      let r := (a + 3*b)/4
      obtain ⟨N, sep⟩ := ok l m (by unfold l m; linarith)
      let L := V ⊓ f (gen a r)
      let R := V ⊓ f (gen l b)
      obtain ⟨i, left⟩ := ih (V := L) (fun p q lt => (ok p q lt).restrict inf_le_left)
        (a := a) (b := r) inf_le_right
      obtain ⟨j, right⟩ := ih (V := R) (fun p q lt => (ok p q lt).restrict inf_le_left)
        (a := l) (b := b) inf_le_right
      refine ⟨max N (max i j), fun n ge u => ?_⟩
      have step := Separates.later (F := F) sep (le_of_max_le_left ge) u
      rw [gen_eq_upperRay_inf_lowerRay, f.map_inf] at le
      rcases step with high | low
      · have sub : (F.atTime n).cell u ⊓ V ≤ R := by
          rw [show R = V ⊓ f (gen l b) from rfl, gen_eq_upperRay_inf_lowerRay, f.map_inf]
          exact le_inf inf_le_right (le_inf high (inf_le_right.trans (le.trans inf_le_right)))
        obtain ⟨p, q, short, patch⟩ := right n (by omega) u
        refine ⟨p, q, short.trans_eq ?_, (le_inf inf_le_left sub).trans patch⟩
        unfold l
        push_cast
        rw [pow_succ]
        ring
      have sub : (F.atTime n).cell u ⊓ V ≤ L := by
        rw [show L = V ⊓ f (gen a r) from rfl, gen_eq_upperRay_inf_lowerRay, f.map_inf]
        refine le_inf inf_le_right (le_inf (inf_le_right.trans (le.trans inf_le_left)) ?_)
        have full : f (upperRay m) ⊔ f (lowerRay r) = ⊤ := by
          rw [← f.map_sup, upperRay_sup_lowerRay_of_lt (show m < r by unfold m r; linarith),
            f.map_top]
        exact Disjoint.left_le_of_le_sup_left (full.ge.trans' le_top) low
      obtain ⟨p, q, short, patch⟩ := left n (by omega) u
      refine ⟨p, q, short.trans_eq ?_, (le_inf inf_le_left sub).trans patch⟩
      unfold r
      push_cast
      rw [pow_succ]
      ring
    rw [gen_eq_bot_of_ge bad, f.map_bot] at le
    exact ⟨0, fun _ _ _ => ⟨0, b - a,
      by
        rw [Rat.cast_sub, Rat.cast_zero, sub_zero]
        have zw : (b : ℝ) - a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast bad)
        exact (one_mul _).ge.trans (mul_le_mul_of_nonpos_right
          (pow_le_one₀ (by norm_num) (by norm_num)) zw),
      inf_le_right.trans (le.trans bot_le)⟩⟩

theorem Resolves.uniformOn (ok : F.Resolves V (fun q => f (upperRay q)))
    {a b : ℚ} (le : V ≤ f (gen a b)) : F.UniformOn f V := by
  intro t pos
  have lim : Filter.Tendsto (fun k : ℕ => (3/4 : ℝ)^k * ((b : ℝ) - a))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).mul_const ((b : ℝ) - a)
  obtain ⟨k, small⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  obtain ⟨n, bound⟩ := bisect ok le k
  refine ⟨n, fun i => ?_⟩
  obtain ⟨p, q, short, sub⟩ := bound n le_rfl i
  exact ⟨p, q, short.trans_lt small, sub⟩

theorem uniformOn_iff :
    F.UniformOn f V ↔ (∃ a b, V ≤ f (gen a b)) ∧ F.Resolves V (fun q => f (upperRay q)) :=
  ⟨fun h => ⟨h.bounded, h.resolves⟩, fun ⟨⟨_, _, le⟩, h⟩ => h.uniformOn le⟩

end
end LocaleLean.Integration.ObservationFiltration
