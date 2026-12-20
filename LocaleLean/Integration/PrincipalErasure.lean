/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WitnessRestriction
import LocaleLean.Integration.CoframeLaws

/-! # A principal ideal of disappearing regions

If the disappearing regions have a greatest member A then all
comparisons reduce to joining with A. Surjectivity gives an
isomorphism on the upper interval. Its countable meet witnesses
are exactly the old ones in that interval.
-/

open Order SigmaValuation
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "K" => SigmaSublocale Y

variable {M : Type*} [CompleteLattice M] {F : SigmaSublocale X → M}
  (fit : IsFitted X) (m : IsCoframeMap F) {A : SigmaSublocale X}
  (k : ∀ B, F B = ⊥ ↔ B ≤ A)
include fit m k

theorem principal_compare (B C : L) : F B ≤ F C ↔ B ≤ A ⊔ C := by
  constructor
  · intro h
    apply fit
    intro u l
    have d := openSub_isCompl_closedSub u
    have b : B ⊓ closedSub u ≤ A := by
      apply (k _).mp
      rw [m.map_inf]
      exact ((m.isCompl d).disjoint.mono_left
        (h.trans (m.mono (le_sup_right.trans l)))).eq_bot
    exact d.le_left_iff.mpr ((disjoint_iff_inf_le).mpr
      ((le_inf (b.trans (le_sup_left.trans l)) inf_le_right).trans d.inf_eq_bot.le))
  intro h
  refine (m.mono h).trans ?_
  rw [m.map_sup,(k A).mpr le_rfl,bot_sup_eq]

def principal_embedding : Set.Ici A ↪o M :=
  OrderEmbedding.ofMapLEIff (fun x => F x.val) fun x y =>
    (principal_compare fit m k _ _).trans (by rw [sup_eq_right.mpr y.property]; rfl)

def principal_iso (o : Function.Surjective F) : Set.Ici A ≃o M := by
  apply OrderIso.ofSurjective (principal_embedding fit m k)
  intro y
  obtain ⟨x,rfl⟩ := o y
  refine ⟨⟨A ⊔ x,show A ≤ A ⊔ x from le_sup_left⟩,?_⟩
  change F (A ⊔ x) = F x
  rw [m.map_sup,(k A).mpr le_rfl,bot_sup_eq]

theorem principal_iso_apply (o : Function.Surjective F) (x : Set.Ici A) :
    principal_iso fit m k o x = F x.val := rfl

omit m k in
theorem upper_gdelta_iff (fy : IsFitted Y) (e : Set.Ici A ≃o K) (x : Set.Ici A) :
    IsGDelta (e x) ↔ IsGDelta x.val := by
  rw [gdelta_iff_dual_lindelof fy,gdelta_iff_dual_lindelof fit]
  constructor
  · intro g
    have h := (HasCountableMeetWitness.of_dual g).map e.symm
    rw [e.symm_apply_apply] at h
    exact h.of_ici.dual
  intro g
  have h : HasCountableMeetWitness x := HasCountableMeetWitness.ici (.of_dual g)
  exact (h.map e).dual

omit m k in
theorem upper_necessary (e : Set.Ici A ≃o K) : IsGDelta A := by
  let t : Set.Ici A := ⟨A,le_refl A⟩
  have b : e t = ⊥ := bot_unique (e.le_symm_apply.mp (e.symm ⊥).property)
  have d : HasCountableMeetWitness (e t) := by
    rw [b]
    exact .of_dual isLindelof_sigmaSublocale_dual
  have v : HasCountableMeetWitness t := by simpa using d.map e.symm
  exact (gdelta_iff_dual_lindelof fit _).mpr v.of_ici.dual

end SigmaSublocale

namespace SigmaValuation
open SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
  {ν : SigmaValuation Y} (p : μ.nullPieces) (e : Set.Ici p.val ≃o SigmaSublocale Y)
  (n : ∀ z : Set.Ici p.val, ν.outerSub (e z) = 0 ↔ μ.outerSub z.val = 0)

def upper_null_iso : Set.Ici p ≃o ↥ν.nullPieces where
  toFun z :=
    let a : Set.Ici p.val := ⟨z.val.val,z.property⟩
    ⟨e a,(n a).mpr z.val.property⟩
  invFun y :=
    let b := e.symm y.val
    ⟨⟨b.val,(n b).mp (by unfold b; rw [e.apply_symm_apply]; exact y.property)⟩,b.property⟩
  left_inv z := Subtype.ext (Subtype.ext (congrArg
    (fun a : Set.Ici p.val => a.val) (e.symm_apply_apply ⟨z.val.val,z.property⟩)))
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

def upper_exact_iso (fit : IsFitted X) (fy : IsFitted Y)
    (q : μ.exactPieces) (g : Set.Ici q.val.val ≃o SigmaSublocale Y)
    (h : ∀ z : Set.Ici q.val.val, ν.outerSub (g z) = 0 ↔ μ.outerSub z.val = 0) :
    Set.Ici q ≃o ↥ν.exactPieces where
  toFun z :=
    let a : Set.Ici q.val.val := ⟨z.val.val.val,z.property⟩
    ⟨⟨g a,(h a).mpr z.val.val.property⟩,(upper_gdelta_iff fit fy g a).mpr z.val.property⟩
  invFun y :=
    let b := g.symm y.val.val
    ⟨⟨⟨b.val,(h b).mp (by unfold b; rw [g.apply_symm_apply]; exact y.val.property)⟩,
      (upper_gdelta_iff fit fy g b).mp (by unfold b; rw [g.apply_symm_apply]; exact y.property)⟩,
      b.property⟩
  left_inv z := Subtype.ext (Subtype.ext (Subtype.ext (congrArg
    (fun a : Set.Ici q.val.val => a.val) (g.symm_apply_apply ⟨z.val.val.val,z.property⟩))))
  right_inv y := Subtype.ext (Subtype.ext (g.apply_symm_apply _))
  map_rel_iff' := g.le_iff_le

end SigmaValuation
end
