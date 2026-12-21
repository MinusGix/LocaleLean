/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSymmetry
import LocaleLean.Integration.BooleanNulls
import LocaleLean.Integration.DisagreementRegion
import LocaleLean.Integration.RegularLogic

/-! # The part moved by a controlled bit flip

Every prefix test is the region moved by a price-preserving involution
of the observable logic. The same formula for a general closed control
still gives a lattice symmetry.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

/-- A pullback arising from a price-preserving map of the actual logic. -/
def FairMotion (F : L → L) :=
  ∃ f : X →σ X, (∀ x, (μ) (f x) = (μ) x) ∧ pullback f = F

theorem FairMotion.open_region {F : L → L} {D : L} (h : FairMotion F)
    (m : Moved F D) : D ∈ Set.range openSub := by
  obtain ⟨f,_,rfl⟩ := h
  let _ : IsRegularσFrame X := ClopenGenerated.regular random_clopen_cover
  exact moved_open random_basis.principalIdeals m

namespace Toggle
variable {m : Set ℕ} {u : X} (inv : flip m u = u)

theorem closed_control (A : L) :
    closedSub u ⊓ switchOn m u inv A = closedSub u ⊓ action m A := by
  change closedSub u ⊓ (A ⊓ openSub u ⊔ action m A ⊓ closedSub u) = _
  rw [inf_sup_left,inf_left_comm, (closedSub_isCompl_openSub u).inf_eq_bot,
    inf_bot_eq,bot_sup_eq,inf_comm (action m A),← inf_assoc,inf_idem]

theorem moved (ne : m.Nonempty) : Moved (switchOn m u inv) (closedSub u) := by
  refine ⟨_,openSub_isCompl_closedSub _,fun A => ⟨fun h Z => ?_,fun k => ?_⟩⟩
  · change A ⊓ Z = A ⊓ (Z ⊓ openSub u ⊔ action m Z ⊓ closedSub u)
    rw [inf_sup_left,inf_left_comm A Z,inf_eq_left.mpr h,inf_comm Z A,
      inf_left_comm A (action m Z),((openSub_isCompl_closedSub u).disjoint.mono_left h).eq_bot,
      inf_bot_eq,sup_bot_eq]
  obtain ⟨i,hi⟩ := ne
  let B := openSub (bit i)
  have c : IsCompl B (action m B) := by
    unfold B
    rw [action_open,openSub_eq_closedSub (bit_split m i hi)]
    exact closedSub_isCompl_openSub _
  let V := A ⊓ closedSub u
  have e : V ⊓ B = V ⊓ action m B := by
    unfold V
    rw [inf_right_comm,show A ⊓ B = A ⊓ switchOn m u inv B from k B,inf_right_comm,
      inf_assoc,closed_control,← inf_assoc]
  apply (openSub_isCompl_closedSub u).le_left_iff.mpr
  apply disjoint_iff.mpr
  have z : V ⊓ B = ⊥ := bot_unique (le_trans (le_inf inf_le_right (e.le.trans inf_le_right))
    c.inf_eq_bot.le)
  change V = ⊥
  rw [← inf_top_eq V,← c.sup_eq_top,inf_sup_left,← e,z,sup_bot_eq]

theorem fair_control {v : X} (p : IsCompl v u) : FairMotion (switchOn m u inv) := by
  have h := IsCoframeMap.of_iso (switchOn m u inv)
  obtain ⟨f,e,_⟩ := (pullback_iff_opens h).mpr (by
    intro x
    refine ⟨x ⊓ u ⊔ flip m x ⊓ v,?_⟩
    change _ = openSub x ⊓ openSub u ⊔ action m (openSub x) ⊓ closedSub u
    rw [openSub_sup,openSub_inf,openSub_inf,action_open,openSub_eq_closedSub p])
  refine ⟨f,fun x => ?_,e⟩
  rw [← (μ).outerSub_openSub,← pullback_openSub,e,mass,(μ).outerSub_openSub]

end Toggle

theorem clopen_moved (D : Clopen X) {m : Set ℕ} (ne : m.Nonempty) (i : flip m D.elt = D.elt) :
    ∃ F : L → L, FairMotion F ∧ Function.Involutive F ∧ Moved F (openSub D.elt) := by
  have j : flip m D.compl = D.compl := by
    have c : IsCompl (flip m D.elt) (flip m D.compl) :=
      IsCompl.of_eq (by rw [← (flip m).map_inf,D.isCompl'.inf_eq_bot,(flip m).map_bot])
        (by rw [← (flip m).map_sup,D.isCompl'.sup_eq_top,(flip m).map_top])
    rw [i] at c
    exact c.right_unique D.isCompl'
  rw [openSub_eq_closedSub D.isCompl']
  exact ⟨_,fair_control j D.isCompl',twice _ _ _,moved j ne⟩

end CantorSpace.NullPieces
end
