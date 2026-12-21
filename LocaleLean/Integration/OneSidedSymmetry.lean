/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitCoin
import LocaleLean.Integration.StreamHomeomorphism
import LocaleLean.Integration.StreamLaws

/-! # A measure-preserving symmetry taking opens strictly into opens

The cofinite limit logic has the same measured type as the coin
logic. Its presentation inside the coin lattice is proper. This
separates the two continuity requirements even among reversible
measure-preserving stream maps.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation


namespace LimitExamples
open CantorSpace.LimitCoin

theorem realize {F : Filter ℕ} (free : F ≤ cofinite) (ct : F.IsCountablyGenerated) :
    ∃ d : L ≃o L, (∀ z, (μ).outerSub (d z) = (μ).outerSub z) ∧
      Set.range (d ∘ openSub) = opens F := by
  obtain ⟨e,eq⟩ := LimitCoin.copy free ct
  let d := e.symm.sublocales.trans (presentation F)
  refine ⟨d,?_,?_⟩
  · have prices : ∀ z, (LimitCoin.price F).outerSub (e.symm.sublocales z) = (μ).outerSub z := by
      apply ((LimitCoin.price F).outer_agree_iff ((fit_iff F).mpr free) _ random_fitted μ).mpr
      intro a
      rw [OrderIso.sublocales_open,(LimitCoin.price F).outerSub_openSub,eq,e.apply_symm_apply]
    exact fun z => (measured free _).trans (prices z)
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e.symm a,by unfold d; rw [Function.comp_apply,Function.comp_apply,
      OrderIso.trans_apply,OrderIso.sublocales_open]⟩
  rintro ⟨a,rfl⟩
  exact ⟨e a,by unfold d; rw [Function.comp_apply,Function.comp_apply,OrderIso.trans_apply,
    OrderIso.sublocales_open,e.symm_apply_apply]⟩

theorem strict_image :
    ∃ d : L ≃o L, (∀ z, (μ).outerSub (d z) = (μ).outerSub z) ∧
      Set.range (d ∘ openSub) ⊂ Set.range openSub := by
  obtain ⟨d,h,r⟩ := realize (F := cofinite) le_rfl (by rw [Nat.cofinite_eq_atTop]; infer_instance)
  exact ⟨d,h,by rw [r]; exact LimitCoin.proper cofinite_neBot⟩

/-- Inverse image on all sublocales can be invertible even when the
σ-frame map is an embedding with proper range. -/
theorem strict_pullback :
    ∃ a : X →σ X, Function.Injective a ∧ ¬ Function.Surjective a ∧
      (∀ u, μ (a u) = μ u) ∧ ∃ d : L ≃o L, pullback a = d ∧
        ∀ z, (μ).outerSub (d z) = (μ).outerSub z := by
  obtain ⟨d,h,sub⟩ := strict_image
  obtain ⟨a,eq,_⟩ := (pullback_iff_opens
    (Order.IsCoframeMap.of_iso d)).mpr fun u => sub.1 (Set.mem_range_self u)
  have test (u : X) : d (openSub u) = openSub (a u) := by
    rw [← pullback_openSub,eq]
  refine ⟨a,?_,?_,?_,d,eq,h⟩
  · intro u v e
    have p := d.injective (show d (openSub u) = d (openSub v) by rw [test,test,e])
    exact le_antisymm (openSub_le_openSub_iff.mp p.le) (openSub_le_openSub_iff.mp p.ge)
  · intro sur
    apply sub.2
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := sur u
    exact ⟨v,test v⟩
  intro u
  simpa only [test,(μ).outerSub_openSub] using h (openSub u)

/-- The proper embedding is right cancellable against maps into
arbitrary σ-frames. -/
theorem proper_epi :
    ∃ a : X →σ X, Function.Injective a ∧ ¬ Function.Surjective a ∧
      (∀ u, μ (a u) = μ u) ∧
      ∀ (Y : Type*) [SigmaFrame Y] (b c : X →σ Y), b.comp a = c.comp a → b = c := by
  obtain ⟨a,i,s,h,d,e,_⟩ := strict_pullback
  exact ⟨a,i,s,h,fun _ _ => epi_of_pullback_surjective a (e.symm ▸ d.surjective)⟩

theorem one_sided :
    ∃ f g : Ω → Ω, MeasurePreserving f m m ∧ MeasurePreserving g m m ∧
      Admissible f ∧ Admissible g ∧ (g ∘ f) =ᶠ[large] id ∧ (f ∘ g) =ᶠ[large] id ∧
      ContinuousOffSmall f ∧ ¬ ContinuousOffSmall g := by
  obtain ⟨d,h,sub⟩ := strict_image
  obtain ⟨f,mf,r⟩ := exists_borel d
  obtain ⟨g,mg,k⟩ := exists_borel d.symm
  have cf := r.opens_iff.mp fun u => sub.1 (Set.mem_range_self u)
  refine ⟨f,g,(matches_fair.transport_iff matches_fair r mf).mp h,
    (matches_fair.transport_iff matches_fair k mg).mp ?_,r.admissible,k.admissible,r.inverse k,
    k.inverse r,cf,fun cg => sub.2 ((r.family_iff k).mpr ⟨cf,cg⟩).ge⟩
  intro z
  rw [← h (d.symm z),d.apply_symm_apply]

end LimitExamples
end
end CantorSpace.ClosedNull
