/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.EquivariantMaps

/-! # Comparing invariant presentations

All regular presentations stable under the inverse action lie inside
the recovered family. Among countably based regular presentations
preserved in both directions there is exactly one.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ] {F : SigmaSublocale Y → SigmaSublocale X}
  {a : X →σ X} {b : Y →σ Y}

variable (fit : IsFitted X) (faith : Random.IsFaithful μ)
  (basis : SigmaFrame.HasCountableBasis X) (erg : Observable.OpenErgodic a)
  (e : SigmaSublocale Y ≃o SigmaSublocale X)

include fit faith basis erg in
theorem predecessor_subset [IsRegularσFrame Y]
    (p : HasPredecessors (pullback a) (Set.range (e ∘ openSub))) :
    Set.range (e ∘ openSub) ⊆ Set.range openSub := by
  let o := e ∘ openSub
  have t : Observable.LocalLaws o := Observable.laws_of_coframe (IsCoframeMap.of_iso e)
  obtain ⟨v,l,r,d⟩ := t.dense_domain fit faith basis
    (fun y => ⟨_,e.isCompl_iff.mp (openSub_isCompl_closedSub y)⟩)
  have m : Observable.OnOpen o (a v) := by
    intro y
    obtain ⟨_,⟨z,rfl⟩,h⟩ := p (o y) (Set.mem_range_self _)
    obtain ⟨u,k⟩ := l z
    exact ⟨a u,by rw [← pullback_openSub,k,(coframe_pullback _).map_inf,pullback_openSub,
      show pullback a (o z) = o y from h]⟩
  have eq : v = ⊤ := by
    by_cases n : v = ⊥
    · exact n.trans (d ⊤ (by rw [n,inf_bot_eq])).symm
    exact erg _ (r _ m) n
  rintro _ ⟨y,rfl⟩
  simpa only [eq,openSub_top,top_inf_eq] using l y

theorem bijective_pullback {f : Y →σ X} (k : Function.Bijective f) :
    Function.Bijective (pullback f) := by
  let d : Y ≃o X := {
    toEquiv := Equiv.ofBijective f k
    map_rel_iff' := by
      intro x y
      exact ⟨fun l => inf_eq_left.mp (k.1 ((f.map_inf _ _).trans (inf_eq_left.mpr l))),
        fun l => f.monotone l⟩ }
  have r : pullback f = d.sublocales := Observable.coframe_ext (coframe_pullback f)
    (IsCoframeMap.of_iso d.sublocales) fun u =>
      (pullback_openSub f _).trans (d.sublocales_open u).symm
  rw [r]
  exact d.sublocales.bijective

theorem conjugation (inj : Function.Injective (pullback a))
    (k : (pullback a) '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub)) :
    ∃ b : Y →σ Y, Function.Bijective b ∧ ∀ D, pullback a (e D) = e (pullback b D) := by
  let G := e.symm ∘ pullback a ∘ e
  have q : IsCoframeMap G := ((IsCoframeMap.of_iso e).comp
    (coframe_pullback a)).comp (IsCoframeMap.of_iso e.symm)
  have t (x) : G (openSub x) ∈ Set.range openSub := by
    have l : pullback a (e (openSub x)) ∈ Set.range (e ∘ openSub) := k ▸
      Set.mem_image_of_mem _ (Set.mem_range_self _)
    obtain ⟨y,s⟩ := l
    exact ⟨y,(e.symm_apply_apply _).symm.trans (congrArg e.symm s)⟩
  obtain ⟨b,j,_⟩ := (pullback_iff_opens q).mpr t
  have r (D) : pullback a (e D) = e (pullback b D) := by
    rw [j,show G D = e.symm (pullback a (e D)) from rfl,e.apply_symm_apply]
  have m (x) : pullback a (e (openSub x)) = e (openSub (b x)) := by
    rw [r,pullback_openSub]
  refine ⟨b,⟨fun x y h => openSub_injective (e.injective (inj (by rw [m,m,h]))),?_⟩,r⟩
  intro y
  have l : e (openSub y) ∈ pullback a '' Set.range (e ∘ openSub) := by
    rw [k]
    exact ⟨y,rfl⟩
  obtain ⟨_,⟨z,rfl⟩,h⟩ := l
  exact ⟨z,openSub_injective (e.injective ((m z).symm.trans h))⟩

include fit faith basis erg in
theorem invariant_presentation [IsRegularσFrame X] [IsRegularσFrame Y]
    (ia : Function.Bijective a)
    (by' : SigmaFrame.HasCountableBasis Y)
    (k : (pullback a) '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  obtain ⟨b,m,r⟩ := conjugation e (bijective_pullback ia).injective k
  have ny := SigmaValuation.along_strict fit faith e
  have gy := ny.clopen_generated
  exact conjugate_opens fit faith basis faith.clopen_generated
    (Conditioning.fitted_of_clopens gy) ny by' gy erg ia m e r

end SigmaSublocale
end
