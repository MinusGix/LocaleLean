/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Observable

/-! # Recognizing all σ-frame presentations, including nonfitted ones

Use equality of observables on a region as the kernel of restriction.
The kernels must detect comparisons and realize the clear congruences.
There is no basis hypothesis and no law. Compare Manuell's clear
criterion for congruential biframes.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem rel_iff_restrictions (Z : SigmaSublocale X) (a b : X) :
    Z.rel a b ↔ Z ⊓ openSub a = Z ⊓ openSub b := by
  constructor
  · intro eq
    apply SigmaSublocale.ext
    intro x y
    rw [openSub_inf_rel',openSub_inf_rel']
    have l := Z.inf_congr (Z.refl x) eq
    have r := Z.inf_congr (Z.refl y) eq
    exact ⟨fun h => Z.trans (Z.symm l) (Z.trans h r),
      fun h => Z.trans l (Z.trans h (Z.symm r))⟩
  have step {u v : X} (le : Z ⊓ openSub u ≤ Z ⊓ openSub v) : Z.rel u (u ⊓ v) := by
    have h : (Z ⊓ openSub u).rel ⊤ v :=
      (le_open_iff_top_rel _ _).mp (le.trans inf_le_right)
    rw [openSub_inf_rel',top_inf_eq,inf_comm v u] at h
    exact h
  intro eq
  exact Z.trans (step eq.le) (Z.symm (by rw [inf_comm a b]; exact step eq.ge))

/-- The clear congruences generate without any principality hypothesis.
This is the σ-frame form of Manuell's clear generation theorem. -/
theorem le_of_all_clear_le {Y Z : SigmaSublocale X}
    (h : ∀ I : SigmaIdeal X, clearCongr I ≤ Y → clearCongr I ≤ Z) : Y ≤ Z := by
  have step (a b : X) (e : Z.rel a b) : Y.rel a (a ⊔ b) := by
    let I := belowClass Y a
    have sub : clearCongr I ≤ Y := by
      intro u v eq d
      change Y.rel a (a ⊔ (u ⊓ d)) ↔ Y.rel a (a ⊔ (v ⊓ d))
      have k := Y.sup_congr (Y.refl a) (Y.inf_congr eq (Y.refl d))
      exact ⟨fun p => Y.trans p k,fun p => Y.trans p (Y.symm k)⟩
    have mem : a ∈ I := by change Y.rel a (a ⊔ a); rw [sup_idem]; exact Y.refl _
    exact (clearCongr_rel_bot I b).mp ((clearCongr I).trans
      ((clearCongr_rel_bot I a).mpr mem) (h I sub a b e))
  intro a b e
  exact Y.trans (step a b e) (Y.symm (by rw [sup_comm]; exact step b a (Z.symm e)))

end SigmaSublocale

namespace Observable
open SigmaSublocale (openSub)
variable {X L : Type*} [SigmaFrame X] [CompleteLattice L] {o : X → L}

/-- Distribution in the region argument, as opposed to the local join
law in the observable argument. Automatic for complemented elements
of a coframe. -/
def StableCut (c : L) : Prop :=
  ∀ (S : Set L) (b : L), (∀ y ∈ S, y ⊓ c ≤ b) → sSup S ⊓ c ≤ b

theorem StableCut.of_complemented {K : Type*} [Order.Coframe K] {c : K}
    (h : IsComplemented c) : StableCut c := by
  obtain ⟨_,comp⟩ := h
  exact fun _ _ le => comp.le_sup_right_iff_inf_left_le.mp (sSup_le fun y hy =>
    comp.le_sup_right_iff_inf_left_le.mpr (le y hy))

theorem StableCut.map {M : Type*} [CompleteLattice M] (e : L ≃o M) {c : L} (h : StableCut c) :
    StableCut (e c) := by
  intro S b le
  apply e.symm.le_iff_le.mp
  rw [e.symm.map_inf,e.symm_apply_apply,e.symm.map_sSup,← sSup_image]
  apply h
  rintro _ ⟨y,hy,rfl⟩
  simpa only [OrderIso.map_inf,OrderIso.symm_apply_apply] using e.symm.monotone (le y hy)

/-- Entirely order-theoretic conditions on a proposed labeling. -/
structure KernelPresentation (o : X → L) : Prop extends LocalLaws o where
  cut : ∀ a, StableCut (o a)
  detect : ∀ x y, (∀ a b, x ⊓ o a = x ⊓ o b → y ⊓ o a = y ⊓ o b) → y ≤ x
  clear : ∀ I : SigmaIdeal X, ∃ z : L, ∀ a b,
    z ⊓ o a = z ⊓ o b ↔ ∀ d, a ⊓ d ∈ I ↔ b ⊓ d ∈ I

namespace KernelPresentation
variable (h : KernelPresentation o)

theorem reflect (x y : L) : h.region x ≤ h.region y ↔ x ≤ y :=
  ⟨fun le => h.detect y x le,fun le => h.mono le⟩

/-- The kernel comparison map preserves all joins in the sublocale
order. In particular its image contains joins of clears. -/
theorem join_le (S : Set L) (Z : SigmaSublocale X) (sub : ∀ x ∈ S, h.region x ≤ Z) :
    h.region (sSup S) ≤ Z := by
  intro a b e
  have step {u v} (he : Z.rel u v) : sSup S ⊓ o u ≤ sSup S ⊓ o v := by
    apply h.cut
    intro x hx
    exact (show x ⊓ o u = x ⊓ o v from sub x hx _ _ he).le.trans
      (inf_le_inf_right _ (le_sSup hx))
  exact le_antisymm (step e) (step (Z.symm e))

theorem onto : Function.Surjective h.region := by
  intro Z
  let S := {x | h.region x ≤ Z}
  refine ⟨sSup S,le_antisymm (h.join_le S Z fun _ hx => hx)
    (SigmaSublocale.le_of_all_clear_le fun I sub => ?_)⟩
  obtain ⟨x,k⟩ := h.clear I
  have eq : h.region x = clearCongr I := SigmaSublocale.ext k
  rw [← eq] at sub ⊢
  exact h.mono (le_sSup (show x ∈ S from sub))

noncomputable def iso : SigmaSublocale X ≃o L :=
  (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff h.region h.reflect) h.onto).symm

theorem iso_open (u : X) : h.iso (openSub u) = o u := by
  have le (z : L) : z ≤ h.iso (openSub u) ↔ z ≤ o u :=
    h.iso.symm_apply_le.symm.trans (h.region_le_open z u)
  exact le_antisymm ((le _).mp le_rfl) ((le _).mpr le_rfl)

include h in
theorem iff_fitted : SigmaSublocale.IsFitted X ↔ MeetDense o := by
  constructor
  · intro fit x y le
    apply (h.reflect _ _).mp
    exact fit _ _ fun a ha => (h.region_le_open y a).mpr
      (le a ((h.region_le_open x a).mp ha))
  intro dense A B sub
  obtain ⟨x,rfl⟩ := h.onto A
  obtain ⟨y,rfl⟩ := h.onto B
  exact h.mono (dense x y fun a le => (h.region_le_open y a).mp
    (sub a ((h.region_le_open x a).mpr le)))

end KernelPresentation

theorem LocalLaws.region_iso {h : LocalLaws o} {e : SigmaSublocale X ≃o L}
    (eq : ∀ u, e (openSub u) = o u) (z : L) : h.region z = e.symm z := by
  apply SigmaSublocale.ext
  intro a b
  rw [SigmaSublocale.rel_iff_restrictions (e.symm z),← e.apply_eq_iff_eq,e.map_inf,
    e.map_inf,e.apply_symm_apply,eq,eq]
  rfl

theorem KernelPresentation.of_iso (e : SigmaSublocale X ≃o L) :
    KernelPresentation (e ∘ openSub) := by
  let h := open_laws.transport e
  have eq (z) := h.region_iso (e := e) (fun _ => rfl) z
  refine ⟨h,fun a => StableCut.map e (StableCut.of_complemented
    ⟨_,openSub_isCompl_closedSub a⟩),?_,?_⟩
  · intro x y sub
    have le : h.region y ≤ h.region x := sub
    rw [eq,eq] at le
    exact e.symm.le_iff_le.mp le
  intro I
  refine ⟨e (clearCongr I),fun a b => ?_⟩
  change (h.region _).rel a b ↔ (clearCongr I).rel a b
  rw [eq,e.symm_apply_apply]

theorem kernel_presentation_iff :
    KernelPresentation o ↔ ∃! e : SigmaSublocale X ≃o L, ∀ a, e (openSub a) = o a := by
  constructor
  · intro h
    refine ⟨_,h.iso_open,fun e eq => ?_⟩
    apply OrderIso.ext
    funext Z
    apply e.symm.injective
    rw [e.symm_apply_apply,← h.region_iso eq]
    exact (h.iso.symm_apply_apply Z).symm
  rintro ⟨e,eq,_⟩
  rw [show o = e ∘ openSub from (funext eq).symm]
  exact KernelPresentation.of_iso e

/-- Testing only the principal clear congruences suffices when all
σ-ideals are principal. -/
theorem LocalLaws.principal (h : LocalLaws o) (p : SigmaFrame.HasPrincipalIdeals X)
    (cut : ∀ a, StableCut (o a))
    (detect : ∀ x y, (∀ a b, x ⊓ o a = x ⊓ o b → y ⊓ o a = y ⊓ o b) → y ≤ x)
    (principal : ∀ u, ∃ z, ∀ a b, z ⊓ o a = z ⊓ o b ↔ ∀ d, a ⊓ d ≤ u ↔ b ⊓ d ≤ u) :
    KernelPresentation o := by
  refine ⟨h,cut,detect,fun I => ?_⟩
  obtain ⟨u,mem,maximal⟩ := p I
  have test (a) : a ∈ I ↔ a ≤ u := ⟨maximal a,fun le => I.down_closed le mem⟩
  obtain ⟨z,hz⟩ := principal u
  exact ⟨z,fun a b => by simp only [test]; exact hz a b⟩

end Observable
