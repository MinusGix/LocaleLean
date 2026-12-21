/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SplitObservations
import LocaleLean.Integration.AlmostCoin

/-! # Principal agreement can miss a strict refinement, even for fitted logics

In the almost-open fair-coin logic every closed part is an arbitrary
join of singletons, which are observable. Some closed parts are not
open. Splitting along one such part gives two different observable
families with identical principal agreement and all finite prices.
-/

open MeasureTheory LocaleLean.Integration Observable
open SigmaSublocale (openSub closedSub openSub_top openSub_bot openSub_inf openSub_sup)
noncomputable section

namespace LocaleLean.Integration.AlmostOpen
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [MeasurableSingletonClass Ω]
    (m : Measure Ω) (single : ∀ x, m {x} = 0)
include single

theorem joined_closed (u : AlmostOpen m) : Joined (closedSub u) := by
  apply joined_iff.mpr
  let p (x : Ω) := (nullClopen m (measurableSet_singleton x) (single x)).elt
  refine ⟨(openSub ∘ p) '' u.valᶜ,?_,le_antisymm (sSup_le ?_) ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact Set.mem_range_self _
  · rintro _ ⟨x,h,rfl⟩
    apply (openSub_isCompl_closedSub u).le_right_iff.mpr
    rw [disjoint_iff,Function.comp_apply,← openSub_inf]
    have e : p x ⊓ u = ⊥ := by
      apply Subtype.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun y k =>
        h ((Set.mem_singleton_iff.mp k.1) ▸ k.2)
    rw [e,openSub_bot]
  intro a b r
  change a ⊔ u = b ⊔ u
  apply Subtype.ext
  ext x
  change (x ∈ a.val ∨ x ∈ u.val) ↔ x ∈ b.val ∨ x ∈ u.val
  by_cases k : x ∈ u.val
  · simp [k]
  have e : a ⊓ p x = b ⊓ p x := r _ (Set.mem_image_of_mem (openSub ∘ p) k)
  have q : a.val ∩ {x} = b.val ∩ {x} := congrArg Subtype.val e
  simpa only [k,or_false,Set.mem_inter_iff,Set.mem_singleton_iff,and_true] using
    Set.ext_iff.mp q x

end LocaleLean.Integration.AlmostOpen

namespace CantorSpace.AlmostCoin
open AlmostOpen NoAlarm

theorem nonclopen : ∃ u : Tests, ¬ IsComplemented u := by
  let f : RandomOpens ≃o R.Quotient := OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff reports fun x y =>
      ⟨fun h => inf_eq_left.mp (reports_bijective.injective
        ((reports.map_inf x y).trans (inf_eq_left.mpr h))),fun h => reports.monotone h⟩)
    reports_bijective.surjective
  let q := SigmaSublocale.Quotient.mkHom R
  obtain ⟨u,e⟩ : ∃ u, q u = f alarm := by
    generalize f alarm = t
    induction t using SigmaSublocale.Quotient.inductionOn
    exact ⟨_,rfl⟩
  refine ⟨u,?_⟩
  rintro ⟨v,h⟩
  apply no_complement
  refine ⟨f.symm (q v),f.isCompl_iff.mpr ?_⟩
  rw [f.apply_symm_apply,← e]
  exact IsCompl.of_eq (by rw [← q.map_inf,h.inf_eq_bot,q.map_bot])
    (by rw [← q.map_sup,h.sup_eq_top,q.map_top])

theorem different_logics :
    ∃ (Y : Type) (_ : SigmaFrame Y) (e : SigmaSublocale Y ≃o Region),
      SigmaSublocale.IsFitted Y ∧ Set.range openSub ⊂ Set.range (e ∘ openSub) ∧
      PrincipalAgreement (Set.range (e ∘ openSub)) = PrincipalAgreement (Set.range openSub) ∧
      NullAgreement (Set.range (e ∘ openSub)) ≠ NullAgreement (Set.range openSub) ∧
      ∀ μ : SigmaValuation Tests, μ.IsFiniteValuation →
        ∀ Z, (μ.along fit e).outerSub Z = μ.outerSub (e Z) := by
  obtain ⟨u,bad⟩ := nonclopen
  let h := openSub_isCompl_closedSub u
  have miss : closedSub u ∉ Set.range openSub := by
    rintro ⟨v,e⟩
    have c : IsCompl (openSub u) (openSub v) := e.symm ▸ h
    apply bad
    refine ⟨v,IsCompl.of_eq (bot_unique (SigmaSublocale.openSub_le_openSub_iff.mp ?_))
      (top_unique (SigmaSublocale.openSub_le_openSub_iff.mp ?_))⟩
    · rw [openSub_inf,c.inf_eq_bot,openSub_bot]
    rw [openSub_sup,c.sup_eq_top,openSub_top]
  refine ⟨SplitLogic _ _,inferInstance,SplitLogic.regions h,SplitLogic.fitted fit,
    ⟨SplitLogic.contains h,fun sub => miss (sub (SplitLogic.right h))⟩,
    (SplitLogic.principal_iff_same h).mpr
      ⟨joined_open u,joined_closed _ cantorMeasure_singleton _⟩,?_,fun μ _ => ?_⟩
  · intro e
    have k := finer_iff (T := SplitLogic.family h) (opens_closed Tests)
    exact miss (k.mp (fun _ _ a => e.symm ▸ a) (SplitLogic.right h))
  exact SplitLogic.prices h fit μ

end CantorSpace.AlmostCoin
end
