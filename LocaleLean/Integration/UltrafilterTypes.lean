/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UltrafilterLogic

/-! # The order type remembers the free ultrafilter up to permutation

The complemented atoms identify the old points and the remaining
atom records the ultrafilter on them. The order type is therefore
a complete invariant of the ultrafilter up to a bijection.
-/

open TopologicalSpace SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration Order SpatialRegions SpatialRegions.FilterOpens
open scoped ENNReal
noncomputable section
namespace FreeUltrafilterLogic

variable {u v : Free}

theorem old_dots {A : Region u} :
    IsAtom A ∧ IsComplemented A ↔ ∃ x, dot u x = A := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  constructor
  · rintro ⟨k,c⟩
    obtain ⟨i,e⟩ := option_surjective (spec u) (Point.ofAtom k)
    have t : SigmaSublocale.kernel (option (spec u) i) = A :=
      (congrArg (fun p : Point (Logic u) => SigmaSublocale.kernel p) e).trans
        (Point.kernel_ofAtom k)
    cases i with
    | none => exact ((extra_character u).mpr t.symm |>.2 <| c).elim
    | some x => exact ⟨x,t⟩
  rintro ⟨x,rfl⟩
  exact ⟨minimal _,_,atom_compl _⟩

theorem dot_injective (u : Free) : Function.Injective (dot u) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact dot_inj

variable (e : Region u ≃o Region v)

theorem moves_extra : e (extra u) = extra v := by
  obtain ⟨a,k⟩ := (extra_character u).mpr rfl
  refine (extra_character v).mp ⟨(e.isAtom_iff _).mpr a,?_⟩
  rintro ⟨C,h⟩
  exact k ⟨e.symm C,e.isCompl_iff.mpr (by rwa [e.apply_symm_apply])⟩

theorem moves_dot (x : ℕ) : ∃ y, dot v y = e (dot u x) := by
  obtain ⟨a,B,k⟩ := old_dots.mpr (show ∃ t, dot u t = dot u x from ⟨x,rfl⟩)
  exact old_dots.mp ⟨(e.isAtom_iff _).mpr a,_,e.isCompl_iff.mp k⟩

def rename : Equiv.Perm ℕ where
  toFun x := (moves_dot e x).choose
  invFun y := (moves_dot e.symm y).choose
  left_inv x := dot_injective u (by
    rw [(moves_dot e.symm _).choose_spec,(moves_dot e _).choose_spec,e.symm_apply_apply])
  right_inv y := dot_injective v (by
    rw [(moves_dot e _).choose_spec,(moves_dot e.symm _).choose_spec,e.apply_symm_apply])

theorem rename_dot (x) : dot v (rename e x) = e (dot u x) := (moves_dot e x).choose_spec

theorem rename_sets (S : Set ℕ) : S ∈ u.val ↔ rename e '' S ∈ v.val := by
  obtain ⟨c,rfl⟩ := (parts u).surjective S
  let d : Part v := ⟨_,_,e.isCompl_iff.mp c.isCompl'⟩
  have t : rename e '' (parts u c) = parts v d := by
    ext x
    obtain ⟨x,rfl⟩ := (rename e).surjective x
    rw [Set.mem_image_equiv,Equiv.symm_apply_apply,parts_apply,parts_apply,rename_dot]
    exact e.le_iff_le.symm
  rw [t,← extra_le,← extra_le,← moves_extra e]
  exact e.le_iff_le.symm

def described (u : Free) : Region u ≃o model (base u) := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  exact regions (spec u)

def reindex (f : Equiv.Perm ℕ) (h : ∀ S : Set ℕ, S ∈ u.val ↔ f '' S ∈ v.val) :
    model (base u) ≃o model (base v) := by
  let r := f.toOrderIsoSet.prodCongr (OrderIso.refl Prop)
  have k (z : Set ℕ × Prop) :
      (¬z.2 → z.1ᶜ ∈ base u) ↔ (¬(r z).2 → (r z).1ᶜ ∈ base v) := by
    change (¬z.2 → z.1ᶜ ∈ u.val) ↔ (¬z.2 → (f '' z.1)ᶜ ∈ v.val)
    rw [h,Set.image_compl_eq f.bijective]
  exact OrderIso.ofSurjective (f := {
    toFun z := ⟨r z.val,(k _).mp z.property⟩
    inj' := fun _ _ m => Subtype.ext (r.injective (congrArg Subtype.val m))
    map_rel_iff' := r.le_iff_le }) (fun w => by
      obtain ⟨z,t⟩ := r.surjective w.val
      exact ⟨⟨z,(k _).mpr (t.symm ▸ w.property)⟩,Subtype.ext t⟩)

theorem isomorphic_iff :
    Nonempty (Region u ≃o Region v) ↔
      ∃ f : Equiv.Perm ℕ, ∀ S : Set ℕ, S ∈ u.val ↔ f '' S ∈ v.val :=
  ⟨fun ⟨e⟩ => ⟨_,rename_sets e⟩,fun ⟨f,h⟩ =>
    ⟨(described u).trans ((reindex f h).trans (described v).symm)⟩⟩

end FreeUltrafilterLogic
end
