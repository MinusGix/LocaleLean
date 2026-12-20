/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CoframeMaps
import LocaleLean.Integration.Adherence
import LocaleLean.SigmaFrame.RegularInterpolation
import LocaleLean.SigmaSublocale.Reconstruction

/-! # An order test for the region where two maps disagree

A pair of maps into a regular σ-locale has a generalized closed
equalizer, computed by disjoint pairs of observations. On a domain
with principal σ-ideals its complement is observable.
-/

namespace Order
variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

def AgreeOn (F G : L → M) (A : M) := ∀ Z, A ⊓ F Z = A ⊓ G Z

/-- The complement of the largest region on which the maps agree. -/
def Disagreement (F G : L → M) (D : M) :=
  ∃ C, IsCompl C D ∧ ∀ A, A ≤ C ↔ AgreeOn F G A

omit [CompleteLattice L] in
theorem Disagreement.unique {T : Type*} [Coframe T] {F G : L → T} {B D : T}
    (a : Disagreement F G B) (b : Disagreement F G D) : B = D := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨K,k,l⟩ := b
  have e := le_antisymm ((l _).mpr ((h C).mp le_rfl)) ((h _).mpr ((l K).mp le_rfl))
  subst K
  exact c.right_unique k

theorem Disagreement.map {F G : L → L} {J K : M → M} {D : L} (e : L ≃o M)
    (a : ∀ x, J (e x) = e (F x)) (b : ∀ x, K (e x) = e (G x))
    (h : Disagreement F G D) : Disagreement J K (e D) := by
  obtain ⟨C,p,t⟩ := h
  refine ⟨_,e.isCompl_iff.mp p,fun A => ?_⟩
  obtain ⟨B,rfl⟩ := e.surjective A
  rw [e.le_iff_le,t]
  constructor
  · intro k Z
    obtain ⟨X,rfl⟩ := e.surjective Z
    rw [a,b,← e.map_inf,← e.map_inf,k]
  intro k X
  apply e.injective
  rw [e.map_inf,e.map_inf,← a,← b,k]

/-- The part moved by one endomorphism, without taking its closure. -/
abbrev Moved (F : L → L) (D : L) := Disagreement id F D

theorem moved_map_iff {F : L → L} {G : M → M} {D : L} (e : L ≃o M)
    (a : ∀ x, G (e x) = e (F x)) : Moved G (e D) ↔ Moved F D := by
  refine ⟨fun k => ?_,Disagreement.map e (fun _ => rfl) a⟩
  have b (y : M) : F (e.symm y) = e.symm (G y) := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [a,e.symm_apply_apply,e.symm_apply_apply]
  simpa only [e.symm_apply_apply] using Disagreement.map e.symm (J := id) (fun _ => rfl) b k

end Order

open SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {f g : X →σ Y} {A : SigmaSublocale Y}

theorem agree_pullback_iff (fit : IsFitted X) :
    Order.AgreeOn (pullback f) (pullback g) A ↔
      ∀ a, A ⊓ openSub (f a) = A ⊓ openSub (g a) := by
  have sub (p q : X →σ Y)
      (e : ∀ a, A ⊓ openSub (p a) = A ⊓ openSub (q a)) (Z : SigmaSublocale X) :
      A ⊓ pullback p Z ≤ A ⊓ pullback q Z := by
    refine le_inf inf_le_left ((gc_directImage_pullback _ _ _).mp (fit _ _ ?_))
    intro a l
    rw [gc_directImage_pullback,pullback_openSub]
    exact (inf_le_inf_left A ((coframe_pullback p).mono l)).trans (by
      rw [pullback_openSub,e]; exact inf_le_right)
  exact ⟨fun h a => by simpa only [pullback_openSub] using h (openSub a),
    fun e Z => le_antisymm (sub _ _ e Z) (sub _ _ (fun a => (e a).symm) Z)⟩

def equalizer (f g : X →σ Y) : SigmaSublocale Y :=
  ⨅ a, ⨅ b, ⨅ _ : a ⊓ b = ⊥, closedSub (f a ⊓ g b)

theorem le_equalizer_iff :
    A ≤ equalizer f g ↔ ∀ a b, a ⊓ b = ⊥ → A ⊓ openSub (f a) ⊓ openSub (g b) = ⊥ := by
  simp only [equalizer,le_iInf_iff, (closedSub_isCompl_openSub _).le_left_iff,
    disjoint_iff,openSub_inf,inf_assoc]

theorem equalizer_symm (f g : X →σ Y) : equalizer f g = equalizer g f := by
  have h (p q : X →σ Y) : equalizer p q ≤ equalizer q p := by
    refine le_equalizer_iff.mpr fun a b e => ?_
    rw [inf_right_comm]
    exact le_equalizer_iff.mp le_rfl b a ((inf_comm b a).trans e)
  exact le_antisymm (h f g) (h g f)

theorem equalizer_closed (pr : SigmaFrame.HasPrincipalIdeals Y) (f g : X →σ Y) :
    ∃ u, equalizer f g = closedSub u := by
  let J := generalizedClosedStar (equalizer f g)
  obtain ⟨u,m,r⟩ := pr J
  have e : J = SigmaIdeal.principal u :=
    le_antisymm (fun {a} h => r a h) (fun {_} h => J.down_closed h m)
  have t : genClosure (equalizer f g) = closedSub u :=
    (congrArg generalizedClosed e).trans (generalizedClosed_principal u)
  refine ⟨u,le_antisymm ((le_genClosure _).trans_eq t) ?_⟩
  rw [← t]
  have h := (le_genClosure_iff _ (equalizer f g)).mp le_rfl
  exact _root_.le_iInf fun a => _root_.le_iInf fun b => _root_.le_iInf fun d =>
    h _ (_root_.iInf_le_of_le a (_root_.iInf_le_of_le b (_root_.iInf_le _ d)))

variable [IsRegularσFrame X]

theorem equalizer_le (h : A ≤ equalizer f g) (x : X) :
    A ⊓ openSub (f x) ≤ openSub (g x) := by
  obtain ⟨w,r,e⟩ := IsRegularσFrame.exists_rather_below x
  conv_lhs => rw [e,f.map_σSup,inf_openSub_σSup]
  apply SigmaSublocale.iSup_le
  intro i
  obtain ⟨b,d,v⟩ := r i
  have t : openSub (g x) ⊔ openSub (g b) = ⊤ := by
    rw [← openSub_sup,← g.map_sup,v,g.map_top,openSub_top]
  conv_lhs => rw [← inf_top_eq (A ⊓ _),← t,inf_sup_left,le_equalizer_iff.mp h _ _ d,sup_bot_eq]
  exact inf_le_right

theorem equalizer_iff :
    A ≤ equalizer f g ↔ Order.AgreeOn (pullback f) (pullback g) A := by
  rw [agree_pullback_iff IsRegularσFrame.fitted]
  refine ⟨fun h x => le_antisymm (le_inf inf_le_left (equalizer_le h x))
    (le_inf inf_le_left (equalizer_le (h.trans_eq (equalizer_symm _ _)) x)),fun e => ?_⟩
  apply le_equalizer_iff.mpr
  intro a b d
  rw [e,inf_assoc,← openSub_inf,← g.map_inf,d,g.map_bot,openSub_bot,inf_bot_eq]

theorem disagreement_exists (pr : SigmaFrame.HasPrincipalIdeals Y) (f g : X →σ Y) :
    ∃ u, Order.Disagreement (pullback f) (pullback g) (openSub u) := by
  obtain ⟨u,e⟩ := equalizer_closed pr f g
  exact ⟨u,_,closedSub_isCompl_openSub u,fun A => by rw [← e,equalizer_iff]⟩

theorem disagreement_open (pr : SigmaFrame.HasPrincipalIdeals Y)
    (h : Order.Disagreement (pullback f) (pullback g) A) : A ∈ Set.range openSub := by
  obtain ⟨u,k⟩ := disagreement_exists pr f g
  exact ⟨u,k.unique h⟩

theorem moved_open (pr : SigmaFrame.HasPrincipalIdeals X) {f : X →σ X}
    {D : SigmaSublocale X} (h : Order.Moved (pullback f) D) : D ∈ Set.range openSub := by
  have e : pullback (SigmaFrameHom.id : X →σ X) = id :=
    Observable.coframe_ext (coframe_pullback _) (Order.IsCoframeMap.of_iso (OrderIso.refl _))
      (pullback_openSub _)
  exact disagreement_open (f := SigmaFrameHom.id) (g := f) pr (by rw [e]; exact h)

end SigmaSublocale
end
