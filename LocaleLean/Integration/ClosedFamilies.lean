/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MaximalCuts
import LocaleLean.Integration.RareAntichain

/-! # Completing a family of closed cuts while avoiding a fixed region -/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X

/-- Closed cuts disjoint from K in the ambient coframe. -/
def allowed (K : SigmaSublocale X) : Set (Clopen L) :=
  {a | (∃ u, a.elt = closedSub u) ∧ Disjoint K a.elt}

theorem allowed_hit (fit : IsFitted X) (t : RareAt Y K)
    (a : Clopen L) (n : Y ⊓ a.elt ≠ ⊥) :
    ∃ d ∈ allowed K, Y ⊓ d.elt ≠ ⊥ ∧ Y ⊓ d.elt ≤ Y ⊓ a.elt := by
  have m : ¬ Y ≤ K ⊔ a.compl :=
    fun k => n (a.isCompl'.symm.disjoint.mono_left (t _ k)).eq_bot
  obtain ⟨u,l,h⟩ : ∃ u, K ⊔ a.compl ≤ openSub u ∧ ¬ Y ≤ openSub u := by
    by_contra! q
    exact m (fit _ _ q)
  have o := openSub_isCompl_closedSub u
  exact ⟨⟨_,_,closedSub_isCompl_openSub u⟩,⟨⟨u,rfl⟩,o.le_left_iff.mp (le_sup_left.trans l)⟩,
    fun k => h (o.le_left_iff.mpr (disjoint_iff.mpr k)),
    inf_le_inf_left _ (a.isCompl'.le_left_iff.mpr
      (o.le_left_iff.mp (le_sup_right.trans l)).symm)⟩

include b in
theorem open_codes : Nonempty (X ↪ Set ℕ) := by
  obtain ⟨B,h⟩ := b
  refine ⟨⟨fun x => {i | B i ≤ x}, ?_⟩⟩
  intro u v eq
  exact le_antisymm (h _ _ fun i => (Set.ext_iff.mp eq i).mp)
    (h _ _ fun i => (Set.ext_iff.mp eq i).mpr)

include b in
theorem complete_closed (fit : IsFitted X) (t : RareAt Y K)
    (f : CutFamily Y (Set ℕ)) (p : ∀ i, f.test i ∈ allowed K) :
    ∃ d : CutFamily Y (Set ℕ), RareAt Y d.rest ∧ ∀ i, d.test i ∈ allowed K := by
  obtain ⟨s,d,m,u,r,v⟩ := f.complete (basis_regions X) _ p (allowed_hit fit t)
  let lo : Set ℕ ↪ s := ⟨fun i => ⟨_,m (Set.mem_range_self i)⟩,
    fun _ _ e => f.test_injective (congrArg Subtype.val e)⟩
  obtain ⟨code⟩ := open_codes b
  choose a h using fun i : s => (u i.property).1
  let hi : s ↪ Set ℕ := ⟨fun i => code (a i),fun i j e => Subtype.ext
    (Clopen.ext ((h i).trans ((congrArg closedSub (code.injective e)).trans (h j).symm)))⟩
  obtain ⟨e⟩ := Function.Embedding.antisymm lo hi
  refine ⟨d.reindex e.toEmbedding,d.rare_reindex r e.surjective,fun i => ?_⟩
  change d.test (e i) ∈ allowed K
  rw [v]
  exact u (e i).property

include g b

theorem closed_cover (h : RegularMeet ℕ Y) (r : IsRare Y) (n : Y ≠ ⊥)
    (l : K ≤ Y) (t : RareAt Y K) :
    ∃ d : CutFamily Y (Set ℕ), RareAt Y d.rest ∧ ∀ i, d.test i ∈ allowed K := by
  obtain ⟨V,c,o⟩ := antichain_avoiding g b h r n (fun _ => K)
    (by rw [_root_.iSup_const]; exact RareAt.down r l) (fun _ => t)
  let f : CutFamily Y (Set ℕ) := ⟨fun i => ⟨_,_,closedSub_isCompl_openSub (V i)⟩,
    fun i => (c i).1,o⟩
  apply complete_closed b (Conditioning.fitted_of_clopens g) t f
  intro i
  exact ⟨⟨_,rfl⟩,by simpa using (c i).2⟩


end SigmaValuation.RegularAvoidance
end
