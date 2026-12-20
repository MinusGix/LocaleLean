/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntrinsicRareRecovery
import LocaleLean.Integration.RareProduct

/-! # Product intervals cofinally in the internally rare ideal

Above any internally rare part of a nonzero rare countable meet of
regular regions lies another such part above which the entire remaining
interval is a product of continuum many nontrivial lower intervals.
The internally rare parts there form a product of internally rare ideals.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X
variable (h : RegularMeet ℕ Y) (r : IsRare Y) (n : Y ≠ ⊥)
include g b h r n

theorem increase (l : K ≤ Y) (t : RareAt Y K) :
    ∃ A ∈ rareParts Y, K < A := by
  obtain ⟨x,k,d⟩ : ∃ x ∈ rareParts Y, ¬ x ≤ K := by
    by_contra! m
    have j := (intrinsic_cover g b h r).ge.trans (_root_.sSup_le m)
    exact n (bot_unique (t ⊥ (j.trans le_sup_left)))
  refine ⟨_,⟨sup_le l k.1,?_⟩,lt_of_le_not_ge le_sup_left (fun u => d (le_sup_right.trans u))⟩
  intro v z
  rw [sup_assoc] at z
  exact k.2 v (t _ z)

/-- The lower endpoint can be taken strictly larger than any prescribed
member. Even the ambient closed regions doing the cutting miss it. -/
theorem above (l : K ≤ Y) (t : RareAt Y K) :
    ∃ f : CutFamily Y (Set ℕ), K < f.rest ∧ RareAt Y f.rest ∧
      (⨆ i, f.piece i) = Y ∧ (∀ i, f.test i ∈ allowed f.rest) ∧
      (⨆ i, f.rest ⊓ f.piece i) < f.rest ⊓ ⨆ i, f.piece i := by
  obtain ⟨A,m,k⟩ := increase g b h r n l t
  obtain ⟨f,u,v⟩ := closed_cover g b h r n m.1 m.2
  have w : A ≤ f.rest :=
    le_inf m.1 (_root_.le_iInf fun i => (f.test i).isCompl'.le_right_iff.mpr (v i).2)
  have j := k.trans_le w
  exact ⟨f,j,u,f.cover_iff.mp u,fun i =>
    ⟨(v i).1,(f.test i).isCompl'.symm.disjoint.mono_left (f.misses i)⟩,
    f.failure u (ne_bot_of_gt j)⟩

omit n in
theorem choices (f : CutFamily Y (Set ℕ)) (m : RareAt Y f.rest) :
    Nonempty (Set (Set ℕ) ↪o {x : Set.Icc f.rest Y // RareAt Y x.val}) := by
  have k (i) : ∃ x : rareParts (f.piece i), x.val ≠ ⊥ :=
    exists_part g b (h.cut ⟨_,(f.test i).isCompl'⟩) (RareAt.down r inf_le_left) (f.nonzero i)
  choose x d using k
  exact ⟨(f.choices x d).trans (f.rareProduct (basis_regions X) m).symm.toOrderEmbedding⟩

theorem large_above (l : K ≤ Y) (t : RareAt Y K) :
    ∃ F : Set (Set ℕ) ↪o L, ∀ S, K < F S ∧ F S ∈ rareParts Y ∧ (F S).NoGDeltaPart := by
  obtain ⟨f,a,p,_⟩ := above g b h r n l t
  obtain ⟨v⟩ := choices g b h r f p
  let F := v.trans (OrderEmbedding.subtype _)
  exact ⟨F.trans (OrderEmbedding.subtype _),fun S => ⟨a.trans_le (v S).val.property.1,
    ⟨(v S).val.property.2,(v S).property⟩,
    no_exact g b h r (v S).val.property.2 (v S).property⟩⟩


end SigmaValuation.RegularAvoidance
end
