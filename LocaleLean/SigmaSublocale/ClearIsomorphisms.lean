/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.ClearOrder
import LocaleLean.Measure.LawTransport

/-! # The full isomorphism theorem for clear orders

On arbitrary fitted σ-frames an isomorphism of clear orders
preserving the subset of principal clears in both directions
comes from a unique isomorphism of the observable logics.
-/

open Order
noncomputable section
namespace SigmaSublocale.ClearOrder
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (f : IsFitted X) (g : IsFitted Y)

theorem ext {a b : ClearOrder X}
    (h : ∀ u, a.val ≤ closedSub u ↔ b.val ≤ closedSub u) : a = b := by
  obtain ⟨_,I,rfl⟩ := a
  obtain ⟨_,J,rfl⟩ := b
  have t : I = J := SetLike.ext fun u => (zero I u).symm.trans ((h u).trans (zero J u))
  subst J
  rfl

theorem principal_injective : Function.Injective (principal (X := X)) := by
  intro u v h
  have z (w : X) : w ≤ u ↔ w ≤ v := by
    change w ∈ SigmaIdeal.principal u ↔ w ∈ SigmaIdeal.principal v
    rw [← zero,← zero]
    exact iff_of_eq (congrArg (fun a : ClearOrder X => a.val ≤ closedSub w) h)
  exact le_antisymm ((z _).mp le_rfl) ((z _).mpr le_rfl)

def Marked (e : ClearOrder X ≃o ClearOrder Y) :=
  ∀ b, b ∈ Set.range principal ↔ e b ∈ Set.range principal

def logic (e : ClearOrder X ≃o ClearOrder Y) (m : Marked e) : X ≃o Y := by
  choose r h using (fun u => (m _).mp (Set.mem_range_self u))
  have k (x y : X) : r x ≤ r y ↔ x ≤ y := by
    rw [← compare g,← compare f,h,h,ClosureBelow.map_iff]
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff r k)
  intro y
  obtain ⟨x,l⟩ := e.surjective (principal y)
  obtain ⟨u,rfl⟩ := (m x).mpr ⟨y,l.symm⟩
  exact ⟨u,principal_injective ((h u).trans l)⟩

theorem logic_apply (e : ClearOrder X ≃o ClearOrder Y) (m : Marked e) (u : X) :
    principal (logic f g e m u) = e (principal u) :=
  ((m _).mp (Set.mem_range_self u)).choose_spec

variable (i : X ≃o Y)

def ideal (I : SigmaIdeal X) : SigmaIdeal Y where
  carrier := i.symm ⁻¹' (I : Set X)
  down_closed := fun _ _ l => I.down_closed (i.symm.monotone l)
  bot_mem := by change i.symm ⊥ ∈ I; rw [i.symm.map_bot]; exact I.bot_mem
  σSup_mem z h := by
    change i.symm (SigmaCompleteLattice.σSup z) ∈ I
    rw [i.symm.map_σSup]
    exact I.σSup_mem _ h

theorem image (I : SigmaIdeal X) :
    i.sublocales (clearCongr I) = clearCongr (ideal i I) := by
  apply SigmaSublocale.ext
  intro a b
  change (∀ d : X, i.symm a ⊓ d ∈ I ↔ i.symm b ⊓ d ∈ I) ↔
    (∀ d : Y, i.symm (a ⊓ d) ∈ I ↔ i.symm (b ⊓ d) ∈ I)
  simp only [i.symm.map_inf]
  exact i.symm.surjective.forall

def transport (a : ClearOrder X) : ClearOrder Y :=
  ⟨i.sublocales a.val,by
    obtain ⟨_,I,rfl⟩ := a
    exact ⟨_,(image i I).symm⟩⟩

theorem transport_principal (u : X) : transport i (principal u) = principal (i u) := by
  have z : ideal i (SigmaIdeal.principal u) = SigmaIdeal.principal (i u) :=
    SetLike.ext fun _ => i.symm_apply_le
  exact Subtype.ext ((image i _).trans (congrArg clearCongr z))

def onClears : ClearOrder X ≃o ClearOrder Y where
  toFun := transport i
  invFun := transport i.symm
  left_inv a := Subtype.ext (i.sublocales.symm_apply_apply a.val)
  right_inv b := Subtype.ext (i.sublocales.apply_symm_apply b.val)
  map_rel_iff' := i.sublocales.le_iff_le

theorem marked : Marked (onClears i) := by
  intro a
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(transport_principal i u).symm⟩
  rintro ⟨v,t⟩
  exact ⟨i.symm v,(onClears i).injective ((transport_principal i _).trans
    ((congrArg principal (i.apply_symm_apply v)).trans t))⟩

include g in
theorem agrees {e : ClearOrder X ≃o ClearOrder Y}
    (h : ∀ u, principal (i u) = e (principal u)) : onClears i = e := by
  apply OrderIso.ext
  funext a
  apply ext
  intro v
  obtain ⟨u,rfl⟩ := i.surjective v
  rw [← closure g,← closure g,h,← show onClears i (principal u) = e (principal u) from
    (transport_principal i _).trans (h u),ClosureBelow.map_iff]
  rw [show onClears i (principal u) = e (principal u) from
    (transport_principal i _).trans (h u),ClosureBelow.map_iff]

def isoEquiv : {e : ClearOrder X ≃o ClearOrder Y // Marked e} ≃ (X ≃o Y) where
  toFun e := logic f g e.val e.property
  invFun j := ⟨onClears j,marked j⟩
  left_inv e := Subtype.ext (agrees g _ (logic_apply f g _ e.property))
  right_inv j := OrderIso.ext (funext fun u =>
    principal_injective ((logic_apply f g _ (marked j) u).trans (transport_principal j _)))

theorem isomorphism_apply (e : ClearOrder X ≃o ClearOrder Y) (m : Marked e)
    (a : ClearOrder X) : (logic f g e m).sublocales a.val = (e a).val :=
  congrArg Subtype.val (DFunLike.congr_fun (agrees g _ (logic_apply f g e m)) a)

theorem sublocales_unique {s t : SigmaSublocale X ≃o SigmaSublocale Y}
    (h : ∀ a : ClearOrder X, s a.val = t a.val) : s = t := by
  have l (x y) : s x ≤ y ↔ t x ≤ y := by
    rw [← s.le_symm_apply,← t.le_symm_apply]
    constructor
    · intro r
      exact le_of_all_clear_le fun I k => t.le_symm_apply.mpr
        ((h (entry I)).ge.trans (s.le_symm_apply.mp (k.trans r)))
    intro r
    exact le_of_all_clear_le fun I k => s.le_symm_apply.mpr
      ((h (entry I)).le.trans (t.le_symm_apply.mp (k.trans r)))
  exact OrderIso.ext (funext fun x => le_antisymm ((l _ _).mpr le_rfl) ((l _ _).mp le_rfl))

end SigmaSublocale.ClearOrder
end
