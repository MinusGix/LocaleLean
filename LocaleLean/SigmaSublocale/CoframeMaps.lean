/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Observable
import LocaleLean.PullbackSublocale

/-! # Coframe maps out of a sublocale lattice

For a fitted σ-frame the local laws on a choice of images of opens
are precisely the conditions for a unique coframe homomorphism.
No assumption about the observability of the images is needed.
-/

namespace Order

/-- A plain function preserving arbitrary meets and finite joins. -/
structure IsCoframeMap {L K : Type*} [CompleteLattice L] [CompleteLattice K]
    (F : L → K) : Prop where
  map_bot : F ⊥ = ⊥
  map_sup : ∀ x y, F (x ⊔ y) = F x ⊔ F y
  map_sInf : ∀ S, F (sInf S) = sInf (F '' S)

namespace IsCoframeMap
variable {L K R : Type*} [CompleteLattice L] [CompleteLattice K] [CompleteLattice R]
  {F : L → K} (h : IsCoframeMap F)
include h

theorem mono : Monotone F := fun _ _ le =>
  sup_eq_right.mp ((h.map_sup _ _).symm.trans (congrArg F (sup_eq_right.mpr le)))

theorem map_top : F ⊤ = ⊤ := by simpa using h.map_sInf ∅

theorem map_inf (x y) : F (x ⊓ y) = F x ⊓ F y := by simpa using h.map_sInf {x,y}

theorem map_iInf {ι : Sort*} (f : ι → L) : F (⨅ i, f i) = ⨅ i, F (f i) := by
  rw [← sInf_range,h.map_sInf,← Set.range_comp]
  rfl

theorem comp {G : K → R} (k : IsCoframeMap G) : IsCoframeMap (G ∘ F) where
  map_bot := by rw [Function.comp_apply,h.map_bot,k.map_bot]
  map_sup x y := by simp only [Function.comp_apply,h.map_sup,k.map_sup]
  map_sInf S := by
    rw [Function.comp_apply,h.map_sInf,k.map_sInf,Set.image_image]
    rfl

theorem isCompl {x y} (c : IsCompl x y) : IsCompl (F x) (F y) :=
  IsCompl.of_eq (by rw [← h.map_inf,c.inf_eq_bot,h.map_bot])
    (by rw [← h.map_sup,c.sup_eq_top,h.map_top])

omit h in
theorem of_iso (e : L ≃o K) : IsCoframeMap e where
  map_bot := e.map_bot
  map_sup := e.map_sup
  map_sInf S := by rw [e.map_sInf,sInf_image]

end IsCoframeMap

variable {M : Type*} [Coframe M]

/-- A meet of complements gives a join stable under every restriction. -/
theorem local_join_of_complements {ι : Sort*} {p q : ι → M} {u v : M}
    (c : IsCompl u v) (d : ∀ i, IsCompl (p i) (q i)) (eq : v = ⨅ i, q i) (z : M) :
    z ⊓ u = ⨆ i, z ⊓ p i := by
  refine le_antisymm (c.inf_left_le_of_le_sup_right ?_) (iSup_le fun i =>
    inf_le_inf_left _ (c.le_left_iff.mpr ((d i).disjoint.mono_right
      (eq.le.trans (iInf_le q i)))))
  rw [eq,sup_iInf_eq]
  refine le_iInf fun i => ?_
  conv_lhs => rw [← inf_top_eq z,← (d i).sup_eq_top,inf_sup_left]
  exact sup_le_sup (le_iSup (fun j => z ⊓ p j) i) inf_le_right

end Order

namespace Observable
open Order SigmaCompleteLattice
open SigmaSublocale (openSub closedSub IsFitted)

variable {X M : Type*} [SigmaFrame X] [Coframe M]
  {F G : SigmaSublocale X → M} {o : X → M}

theorem laws_of_coframe (h : IsCoframeMap F) : LocalLaws (F ∘ openSub) where
  bot := by simp [h.map_bot]
  top := by simp [h.map_top]
  inf a b := by simp only [Function.comp_apply,SigmaSublocale.openSub_inf,h.map_inf]
  join z f := by
    have eq : closedSub (σSup f) = ⨅ i, closedSub (f i) :=
      le_antisymm (le_iInf (SigmaSublocale.closedSub_σSup_le _))
        (SigmaSublocale.le_closedSub_σSup _ _ fun i => iInf_le _ i)
    exact local_join_of_complements (h.isCompl (openSub_isCompl_closedSub _))
      (fun i => h.isCompl (openSub_isCompl_closedSub (f i)))
      ((congrArg F eq).trans (h.map_iInf _)) z

theorem coframe_ext (h : IsCoframeMap F) (k : IsCoframeMap G)
    (eq : ∀ u, F (openSub u) = G (openSub u)) : F = G := by
  have closed (u : X) : F (closedSub u) = G (closedSub u) := by
    have a := h.isCompl (openSub_isCompl_closedSub u)
    rw [eq] at a
    exact a.right_unique (k.isCompl (openSub_isCompl_closedSub u))
  funext Z
  have e := (SigmaSublocale.pullback_id Z).symm
  rw [e,SigmaSublocale.pullback_eq_sInf_constraints,h.map_sInf,k.map_sInf]
  apply congrArg sInf
  apply Set.image_congr
  rintro _ ⟨u,v,_,rfl⟩
  rw [h.map_sup,k.map_sup,eq,closed]

namespace LocalLaws
variable (t : LocalLaws o)
include t

theorem sup (a b : X) : o (a ⊔ b) = o a ⊔ o b := by
  have join (s : ℕ → X) : o (σSup s) = ⨆ i, o (s i) := by
    simpa only [top_inf_eq] using t.join ⊤ s
  rw [sup_eq_σSup,join]
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i
    · exact le_sup_left
    exact le_sup_right
  exact sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl)

theorem on_open (fit : IsFitted X) (u : X) : envelope o (openSub u) = o u := by
  apply le_antisymm
  · exact sInf_le (Set.mem_image_of_mem o (show openSub u ≤ openSub u from le_rfl))
  exact (t.adjunction fit _ _).mp ((t.region_le_open _ _).mpr le_rfl)

theorem coframe (fit : IsFitted X) : IsCoframeMap (envelope o) where
  map_bot := by rw [← SigmaSublocale.openSub_bot,t.on_open fit,t.bot]
  map_sup A B := by
    have mono := (t.adjunction fit).monotone_u
    refine le_antisymm ?_ (sup_le (mono le_sup_left) (mono le_sup_right))
    unfold envelope
    rw [sInf_sup_sInf]
    apply le_iInf₂
    rintro ⟨_,_⟩ ⟨⟨u,h,rfl⟩,⟨v,k,rfl⟩⟩
    change _ ≤ o u ⊔ o v
    rw [← t.sup]
    apply sInf_le
    exact ⟨u ⊔ v,by
      change _ ≤ openSub (u ⊔ v)
      rw [SigmaSublocale.openSub_sup]
      exact sup_le_sup h k,rfl⟩
  map_sInf S := by rw [(t.adjunction fit).u_sInf,sInf_image]

end LocalLaws

theorem local_iff_coframe (fit : IsFitted X) :
    LocalLaws o ↔ ∃! F : SigmaSublocale X → M,
      IsCoframeMap F ∧ ∀ u, F (openSub u) = o u := by
  constructor
  · intro t
    exact ⟨_,⟨t.coframe fit,t.on_open fit⟩,fun _ e =>
      coframe_ext e.1 (t.coframe fit) fun u => (e.2 u).trans (t.on_open fit u).symm⟩
  rintro ⟨F,⟨h,eq⟩,_⟩
  rw [show o = F ∘ openSub from (funext eq).symm]
  exact laws_of_coframe h

end Observable

namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem coframe_pullback (f : X →σ Y) : Order.IsCoframeMap (pullback f) :=
  ⟨pullback_bot f,pullback_sup f,pullback_sInf f⟩

theorem openSub_injective : Function.Injective (openSub : Y → SigmaSublocale Y) :=
  fun _ _ eq => le_antisymm (openSub_le_openSub_iff.mp eq.le) (openSub_le_openSub_iff.mp eq.ge)

theorem pullback_injective : Function.Injective
    (pullback : (X →σ Y) → SigmaSublocale X → SigmaSublocale Y) := by
  intro a b eq
  apply SigmaFrameHom.ext
  intro u
  apply openSub_injective
  rw [← pullback_openSub,← pullback_openSub,eq]

section

variable {U V W : Type*} [SigmaFrame U] [SigmaFrame V] [SigmaFrame W]

/-- A map surjective on regions is an epimorphism of σ-frames. -/
theorem epi_of_pullback_surjective (b : U →σ V) (h : Function.Surjective (pullback b))
    (c d : V →σ W) (eq : c.comp b = d.comp b) : c = d := by
  apply pullback_injective
  funext Z
  obtain ⟨A,rfl⟩ := h Z
  rw [← pullback_comp,← pullback_comp,eq]

end

/-- The observable subcategory consists exactly of maps sending opens to opens. -/
theorem pullback_iff_opens {F : SigmaSublocale X → SigmaSublocale Y}
    (h : Order.IsCoframeMap F) :
    (∃! f : X →σ Y, pullback f = F) ↔ ∀ u, F (openSub u) ∈ Set.range openSub := by
  constructor
  · rintro ⟨f,rfl,_⟩ u
    exact ⟨_,(pullback_openSub f u).symm⟩
  intro m
  choose f eq using m
  let a : X →σ Y := {
    toFun := f
    map_bot' := openSub_injective (by rw [eq,openSub_bot,openSub_bot,h.map_bot])
    map_top' := openSub_injective (by rw [eq,openSub_top,openSub_top,h.map_top])
    map_inf' := fun u v => openSub_injective (by rw [eq,openSub_inf,openSub_inf,eq,eq,h.map_inf])
    map_σSup' := fun s => openSub_injective (by
      have t := (Observable.laws_of_coframe h).join ⊤ s
      simp only [Function.comp_apply,top_inf_eq] at t
      rw [eq,t,openSub_σSup,SigmaSublocale.iSup_eq_sSup]
      change (⨆ i, F (openSub (s i))) = ⨆ i, openSub (f (s i))
      simp_rw [eq]) }
  have t := Observable.coframe_ext (coframe_pullback a) h fun u =>
    (pullback_openSub a u).trans (eq u)
  exact ⟨a,t,fun _ e => pullback_injective (e.trans t.symm)⟩

end SigmaSublocale
