/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperDecisions

/-! # Arbitrary decisions can be pasted along a genuine partition -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

namespace RegionsCover
variable {f : ℕ → Clopen L}

theorem ext (c : RegionsCover f ⊤) {x y : Clopen L}
    (h : ∀ i, x ⊓ f i = y ⊓ f i) : x = y := by
  suffices l : ∀ a b : Clopen L, (∀ i, a ⊓ f i ≤ b) → a ≤ b from
    (l _ _ fun i => (h i).le.trans inf_le_left).antisymm
      (l _ _ fun i => (h i).ge.trans inf_le_left)
  intro a b k
  have m : IsCompl a aᶜ := isCompl_compl
  have e : (⊤ : Clopen L) ≤ aᶜ ⊔ b := c.lub.2 (by
    rintro _ ⟨i,rfl⟩
    rw [sup_comm]
    exact m.le_sup_right_iff_inf_left_le.mpr
      ((inf_comm _ _).le.trans (k i)))
  exact le_trans (inf_top_eq a).ge (by
    rw [inf_comm]
    exact m.inf_left_le_of_le_sup_right (by rwa [sup_comm]))

theorem paste (c : RegionsCover f ⊤) (d : Pairwise (fun i j => Disjoint (f i) (f j)))
    (x : ℕ → Clopen L) : ∃ z, ∀ i, z ⊓ f i = x i ⊓ f i := by
  let u (i : ℕ) := x i ⊓ f i
  let v (i : ℕ) := (x i)ᶜ ⊓ f i
  have eq (i) : u i ⊔ v i = f i := by
    rw [show u i ⊔ v i = (x i ⊔ (x i)ᶜ) ⊓ f i from (inf_sup_right _ _ _).symm,
      sup_compl_eq_top,top_inf_eq]
  let U := ⨅ i, (v i).compl
  let V := ⨅ i, (u i).compl
  have w (i j) : Disjoint (u i) (v j) := by
    by_cases k : i = j
    · subst j
      exact (disjoint_compl_right).mono inf_le_left inf_le_left
    exact (d k).mono inf_le_right inf_le_right
  have l (i) : (u i).elt ≤ U := le_iInf fun j =>
    (show u i ≤ (v j)ᶜ from (w i j).le_compl_right)
  have p : IsCompl U V := by
    apply IsCompl.of_eq
    · apply bot_unique
      apply (c _).mpr
      intro i
      rw [← eq i]
      exact le_inf (inf_le_right.trans (iInf_le _ i)) (inf_le_left.trans (iInf_le _ i))
    · apply top_unique
      unfold V
      rw [sup_iInf_eq]
      exact le_iInf fun i => (u i).isCompl'.sup_eq_top.ge.trans (sup_le_sup_right (l i) _)
  let z : Clopen L := ⟨U,V,p⟩
  refine ⟨z,fun i => le_antisymm ?_ (le_inf (l i) inf_le_right)⟩
  have a : z ≤ (v i)ᶜ := iInf_le (fun j => (v j).compl) i
  change z ⊓ f i ≤ u i
  rw [← eq i,inf_sup_left,(le_compl_iff_disjoint_right.mp a).eq_bot,sup_bot_eq]
  exact inf_le_right (a := z) (b := u i)

end RegionsCover

end Order
end
