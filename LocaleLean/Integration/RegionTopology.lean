/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LocalContinuity
import LocaleLean.Integration.PrincipalAgreement
import LocaleLean.Integration.Adherence
import LocaleLean.Integration.ClopenSublocale

/-! # The old opens among all complemented regions

Every test can be decided on a nonempty relatively open patch of each
nonempty closed sublocale. This argument does not need any law.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

theorem patch_of_not_clear {u : X} {A : SigmaSublocale X}
    (h : ¬ clearCongr (SigmaIdeal.principal u) ≤ A) :
    ∃ v, ¬ v ≤ u ∧ Disjoint (openSub v ⊓ closedSub u) A := by
  rw [clear_principal_le_iff] at h
  push Not at h
  obtain ⟨v,r,d⟩ := h
  have j : closedSub u ⊓ A ≤ closedSub v := by
    rw [le_closedSub_iff_rel_bot,closedSub_inf_rel,bot_sup_eq,sup_comm v u]
    exact A.symm r
  refine ⟨v,d,disjoint_iff.mpr ?_⟩
  rw [inf_assoc]
  exact ((openSub_isCompl_closedSub v).disjoint.mono_right j).eq_bot

theorem decide_part {u : X} (n : u ≠ ⊤) (d : B) :
    ∃ v, ¬ v ≤ u ∧ (openSub v ⊓ closedSub u ≤ d.elt ∨ openSub v ⊓ closedSub u ≤ d.compl) := by
  by_cases k : clearCongr (SigmaIdeal.principal u) ≤ d.elt
  · have l : ¬ clearCongr (SigmaIdeal.principal u) ≤ d.compl := by
      intro r
      have e := d.isCompl'.disjoint k r
      exact n (top_unique ((clear_principal_le_iff _ _).mp e _ trivial))
    obtain ⟨v,h,a⟩ := patch_of_not_clear l
    exact ⟨v,h,.inl (d.isCompl'.le_left_iff.mpr a)⟩
  obtain ⟨v,h,a⟩ := patch_of_not_clear k
  exact ⟨v,h,.inr (d.isCompl'.le_right_iff.mpr a)⟩

variable (pr : SigmaFrame.HasPrincipalIdeals X)

def openTopology : BooleanTopology B where
  opens := Set.range Clopen.ofOpenSub
  top := ⟨⊤,Clopen.ext openSub_top⟩
  inf := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u ⊓ v,Clopen.ext (openSub_inf _ _)⟩
  interior d := Clopen.ofOpenSub (pr (Observable.insideIdeal d.elt)).choose
  greatest d := by
    have a := (pr (Observable.insideIdeal d.elt)).choose_spec
    refine ⟨⟨Set.mem_range_self _,a.1⟩,?_⟩
    rintro _ ⟨⟨v,rfl⟩,l⟩
    exact openSub_mono (a.2 v l)
  decide := by
    rintro _ ⟨u,rfl⟩ n d
    obtain ⟨v,h,k⟩ := decide_part (u := u) (by
      rintro rfl; exact n (Clopen.ext openSub_top)) d
    exact ⟨_,Set.mem_range_self v,fun l => h (openSub_le_openSub_iff.mp l),k⟩

theorem topology_basis (basis : SigmaFrame.HasCountableBasis X) :
    (openTopology pr).CountablyBased := by
  obtain ⟨b,h⟩ := basis
  refine ⟨fun n => Clopen.ofOpenSub (b n),fun _ => Set.mem_range_self _,?_⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ t
  exact openSub_mono (h _ _ (fun i l => openSub_le_openSub_iff.mp (t i (openSub_mono l))))

end SigmaSublocale
end
