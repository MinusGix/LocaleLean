/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamContinuity
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # The observable subgroup on ordinary streams

Observable isomorphisms are represented exactly by homeomorphisms
between conull Gδ sets which preserve nullity in both directions.
The classification uses total stream functions with arbitrary values
outside the domains. Equality is taken modulo small sets.
-/

namespace SigmaSublocale
variable {Y W : Type*} [SigmaFrame Y] [SigmaFrame W]

theorem sublocales_injective : Function.Injective
    (OrderIso.sublocales : (Y ≃o W) → (SigmaSublocale Y ≃o SigmaSublocale W)) := by
  intro a b eq
  apply OrderIso.ext
  funext u
  apply openSub_injective
  rw [← a.sublocales_open,← b.sublocales_open,eq]

/-- An isomorphism on a fitted lattice comes from a logic isomorphism
exactly when it carries the family of opens onto the family of opens. -/
theorem logic_iso_iff (fit : IsFitted Y) (e : SigmaSublocale Y ≃o SigmaSublocale W) :
    (∃! d : Y ≃o W, d.sublocales = e) ↔ Set.range (e ∘ openSub) = Set.range openSub := by
  constructor
  · rintro ⟨d,rfl,_⟩
    rw [show d.sublocales ∘ openSub = openSub ∘ d from funext d.sublocales_open,
      d.surjective.range_comp]
  intro h
  have mem (u) : e (openSub u) ∈ Set.range openSub := h ▸ Set.mem_range_self (f := e ∘ openSub) u
  choose d eq using mem
  have inj : Function.Injective d := fun a b t => openSub_injective (e.injective
    ((eq a).symm.trans ((congrArg openSub t).trans (eq b))))
  have surj : Function.Surjective d := by
    intro v
    obtain ⟨u,t⟩ := (show openSub v ∈ Set.range (e ∘ openSub) from h.symm ▸ Set.mem_range_self _)
    exact ⟨u,openSub_injective ((eq u).trans t)⟩
  let r : Y ≃o W := {
    toEquiv := Equiv.ofBijective d ⟨inj,surj⟩
    map_rel_iff' := by
      intro a b
      change d a ≤ d b ↔ a ≤ b
      rw [← openSub_le_openSub_iff,eq,eq,e.le_iff_le,openSub_le_openSub_iff] }
  have t : r.sublocales = e := Observable.iso_ext fit fun u => (r.sublocales_open u).trans (eq u)
  exact ⟨r,t,fun _ z => sublocales_injective (z.trans t.symm)⟩

end SigmaSublocale

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation


variable {f g : Ω → Ω} {e : L ≃o L} {S T : Set Ω}

/-- Relative preimages of Gδ sets are Gδ on a Gδ continuity domain. -/
theorem relative_preimage (s : IsGδ S) (t : IsGδ T) (c : ContinuousOn f S) :
    IsGδ (S ∩ f ⁻¹' T) := by
  obtain ⟨u,o,rfl⟩ := t.eq_iInter_nat
  rw [Set.preimage_iInter,Set.inter_iInter]
  apply IsGδ.iInter
  intro i
  obtain ⟨v,op,eq⟩ := continuousOn_iff'.mp c _ (o i)
  rw [Set.inter_comm,eq]
  exact op.isGδ.inter s

/-- Both directions preserve ordinary null sets by inverse images. -/
def ConullHomeomorphism (f g : Ω → Ω) : Prop :=
  Tendsto f (ae m) (ae m) ∧ Tendsto g (ae m) (ae m) ∧
  ∃ S T : Set Ω, IsGδ S ∧ IsGδ T ∧ m Sᶜ = 0 ∧ m Tᶜ = 0 ∧
    ∃ d : S ≃ₜ T, (∀ x : S, f x = (d x).val) ∧ (∀ y : T, g y = (d.symm y).val)

theorem Represents.homeomorphism (h : Represents f e) (k : Represents g e.symm)
    (logic : Set.range (e ∘ openSub) = Set.range openSub) :
    ConullHomeomorphism f g := by
  obtain ⟨⟨A,a,ca⟩,⟨B,b,cb⟩⟩ := (h.family_iff k).mp logic
  obtain ⟨U,sub,u,zu⟩ := (large_iff _).mp (inter_mem a (h.inverse k))
  obtain ⟨V',sub',v,zv⟩ := (large_iff _).mp (inter_mem b (k.inverse h))
  have left : Set.LeftInvOn g f U := fun _ hx => (sub hx).2
  have right : Set.LeftInvOn f g V' := fun _ hx => (sub' hx).2
  have cu := ca.mono (show U ⊆ A from fun _ hx => (sub hx).1)
  have cv := cb.mono (show V' ⊆ B from fun _ hx => (sub' hx).1)
  let s := U ∩ f ⁻¹' V'
  let t := V' ∩ g ⁻¹' U
  have su : s ∈ ae m := inter_mem (mem_ae_iff.mpr zu) (h.tendsto_ae (mem_ae_iff.mpr zv))
  have tv : t ∈ ae m := inter_mem (mem_ae_iff.mpr zv) (k.tendsto_ae (mem_ae_iff.mpr zu))
  have ft : Set.MapsTo f s t := fun x hx =>
    ⟨hx.2,show g (f x) ∈ U by rw [left hx.1]; exact hx.1⟩
  have gs : Set.MapsTo g t s := fun y hy =>
    ⟨hy.2,show f (g y) ∈ V' by rw [right hy.1]; exact hy.1⟩
  let d : s ≃ₜ t := {
    toFun := ft.restrict _ _ _
    invFun := gs.restrict _ _ _
    left_inv := fun x => Subtype.ext (left x.property.1)
    right_inv := fun y => Subtype.ext (right y.property.1)
    continuous_toFun := (cu.mono (show s ⊆ U from Set.inter_subset_left)).domRestrict.subtype_mk _
    continuous_invFun :=
      (cv.mono (show t ⊆ V' from Set.inter_subset_left)).domRestrict.subtype_mk _ }
  exact ⟨h.tendsto_ae,k.tendsto_ae,s,t,relative_preimage u v cu,relative_preimage v u cv,
    mem_ae_iff.mp su,mem_ae_iff.mp tv,d,fun _ => rfl,fun _ => rfl⟩

theorem ConullHomeomorphism.continuous (h : ConullHomeomorphism f g) :
    ContinuousOffSmall f ∧ ContinuousOffSmall g ∧
      (g ∘ f) =ᶠ[large] id ∧ (f ∘ g) =ᶠ[large] id := by
  obtain ⟨_,_,s,t,sd,td,sz,tz,d,eq,eq'⟩ := h
  have hs := (large_iff s).mpr ⟨s,Set.Subset.rfl,sd,sz⟩
  have ht := (large_iff t).mpr ⟨t,Set.Subset.rfl,td,tz⟩
  refine ⟨⟨s,hs,continuousOn_iff_continuous_domRestrict.mpr ?_⟩,
    ⟨t,ht,continuousOn_iff_continuous_domRestrict.mpr ?_⟩,?_,?_⟩
  · rw [show s.domRestrict f = (fun x => (d x).val) from funext eq]
    exact continuous_subtype_val.comp d.continuous
  · rw [show t.domRestrict g = (fun y => (d.symm y).val) from funext eq']
    exact continuous_subtype_val.comp d.symm.continuous
  · filter_upwards [hs] with x hx
    change g (f x) = x
    rw [eq ⟨x,hx⟩,eq',d.symm_apply_apply]
  filter_upwards [ht] with y hy
  change f (g y) = y
  rw [eq' ⟨y,hy⟩,eq,d.apply_symm_apply]

/-- Classification of observable automorphisms, with a purely classical
criterion on the two representatives. -/
theorem homeomorphism_iff (f g : Ω → Ω) :
    ConullHomeomorphism f g ↔
      ∃! d : X ≃o X, Represents f d.sublocales ∧ Represents g d.sublocales.symm := by
  constructor
  · intro h
    obtain ⟨a,b,l,r⟩ := h.continuous
    have u := a.admissible h.1
    have v := b.admissible h.2.1
    obtain ⟨e,k,_⟩ := (reversible_iff f).mp ⟨u,g,v,l,r⟩
    obtain ⟨t,_,w⟩ := exists_borel e.symm
    have eq : g =ᶠ[large] t := by
      have right : f ∘ t =ᶠ[large] id := w.inverse k
      filter_upwards [right,w.tendsto.eventually l] with x hx hy
      change f (t x) = x at hx
      change g (f (t x)) = t x at hy
      rwa [hx] at hy
    have j : Represents g e.symm := fun i => (w i).congr (eq.preimage {x : Ω | x i = true})
    obtain ⟨d,rfl,_⟩ := (logic_iso_iff random_fitted e).mpr ((k.family_iff j).mpr ⟨a,b⟩)
    exact ⟨d,⟨k,j⟩,fun _ other => sublocales_injective ((other.1.eq_iff k).mpr .rfl)⟩
  rintro ⟨d,⟨k,j⟩,_⟩
  exact k.homeomorphism j ((logic_iso_iff random_fitted _).mp
    ⟨d,rfl,fun _ eq => sublocales_injective eq⟩)

end
end CantorSpace.ClosedNull
