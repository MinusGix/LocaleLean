/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareBranching

/-! # Disjoint closed cuts and countable closure of relative rarity -/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {u v w z : X}
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

include g b

theorem rareAt_join (h : RegularMeet ℕ Y) (T : ℕ → L)
    (r : IsRare (⨆ i, T i)) (a : ∀ i, RareAt Y (T i)) :
    RareAt Y (⨆ i, T i) := by
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨C,c,l,n⟩
  obtain ⟨i,p⟩ := cut_of_rare_cover g b (h.cut c) T r n l
  exact (rareAt_iff_noCut (basis_regions X)).mp ((a i).cut (basis_regions X) c) p

theorem intrinsic_join (h : RegularMeet ℕ Y) (r : IsRare Y)
    (T : ℕ → L) (l : ∀ i, T i ≤ Y) (a : ∀ i, RareAt Y (T i)) :
    RareAt Y (⨆ i, T i) :=
  rareAt_join g b h T (RareAt.down r (_root_.iSup_le l)) a

/-- A continuum of disjoint closed cuts of a rare countable meet.
The cutting closed regions themselves avoid the full ambient join. -/
theorem antichain_avoiding (h : RegularMeet ℕ Y) (r : IsRare Y) (n : Y ≠ ⊥)
    (T : ℕ → L) (z : IsRare (⨆ i, T i)) (a : ∀ i, RareAt Y (T i)) :
    ∃ V : Set ℕ → X, (∀ s, Y ⊓ closedSub (V s) ≠ ⊥ ∧
      Disjoint (⨆ i, T i) (closedSub (V s))) ∧
      Pairwise (fun s t => Disjoint (Y ⊓ closedSub (V s)) (Y ⊓ closedSub (V t))) := by
  obtain ⟨R,k,e⟩ := h
  let K := Y ⊔ ⨆ i, T i
  have p : IsRare K := by
    intro A t
    unfold K at t
    rw [sup_assoc] at t
    exact z _ (r _ t)
  obtain ⟨V,c,f⟩ := branches g b R (fun i => rareAt_of_regular (k i) p) T
    (fun i => (_root_.le_iSup T i).trans le_sup_right) (e ▸ a) (e ▸ n)
  refine ⟨V,fun s => ?_,fun s t d => ?_⟩
  · obtain ⟨w,l,m⟩ := c s
    refine ⟨fun q => ?_,(openSub_isCompl_closedSub _).le_left_iff.mp (_root_.iSup_le m)⟩
    have u := (openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr q)
    exact w (top_unique ((clear_open_iff _ _).mp (l.trans (e.ge.trans u)) ⊤ inf_le_right))
  · have l : Y ≤ openSub (V s ⊔ V t) := by
      rw [openSub_sup]
      exact le_sup_left.trans (f s t d)
    have o := (openSub_isCompl_closedSub _).le_left_iff.mp l
    rw [closedSub_sup] at o
    apply disjoint_iff.mpr
    rw [show (Y ⊓ closedSub (V s)) ⊓ (Y ⊓ closedSub (V t)) =
      Y ⊓ (closedSub (V s) ⊓ closedSub (V t)) from by rw [inf_inf_inf_comm,inf_idem]]
    exact o.eq_bot

theorem antichain (h : RegularMeet ℕ Y) (r : IsRare Y) (n : Y ≠ ⊥) :
    ∃ V : Set ℕ → X, (∀ s, Y ⊓ closedSub (V s) ≠ ⊥) ∧
      Pairwise (fun s t => Disjoint (Y ⊓ closedSub (V s)) (Y ⊓ closedSub (V t))) := by
  have k : RareAt Y ⊥ := fun _ e => by rwa [bot_sup_eq] at e
  obtain ⟨V,c,o⟩ := antichain_avoiding g b h r n (fun _ => ⊥) (by
    simp only [_root_.iSup_const]
    intro _ e
    rwa [bot_sup_eq] at e) (fun _ => k)
  exact ⟨V,fun s => (c s).1,o⟩


end SigmaValuation.RegularAvoidance
end
