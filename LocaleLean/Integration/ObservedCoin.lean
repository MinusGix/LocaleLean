/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningBasis
import LocaleLean.Integration.OntoRegions
import LocaleLean.Integration.RegularLogic

/-! # Adjoining prices and removing exact exceptions inside the coin

Any countable family of signed prices produces another copy of the
measured coin logic. For each exact null we get a measured self-map
removing precisely its parts, surjective on the entire region lattice.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped LocaleIntegral
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Conditioning
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

theorem observed_copy {ι : Type*} [Countable ι] (s : ι → L¹ₗ μ) :
    ∃ e : X ≃o Space random_fitted s, ∀ u, (μ) u = law random_fitted s (e u) := by
  let _ := ClopenGenerated.regular random_clopen_cover
  let _ := Conditioning.regular random_fitted s
  have f := law_faithful random_fitted s
  exact ClopenCuts.classification randomValuation_faithful f (law_top random_fitted s).symm
    no_atoms (no_atom_of_coin_map (base random_fitted s))
    random_basis (Conditioning.countable_basis random_fitted s random_basis)
    random_clopen_cover f.clopen_generated

theorem observed_map {ι : Type*} [Countable ι] (s : ι → L¹ₗ μ) :
    ∃ b : X →σ X, (∀ u, (μ) (b u) = (μ) u) ∧
    ∃ e : SigmaSublocale (Space random_fitted s) ≃o L,
      ∀ A, pullback b A = e (pullback (base random_fitted s) A) := by
  obtain ⟨e,k⟩ := observed_copy s
  let g := e.symm.toSigmaFrameHom
  let f := base random_fitted s
  refine ⟨g.comp f,fun u => ?_,e.symm.sublocales,fun A => ?_⟩
  · change (μ) (e.symm (f u)) = _
    rw [k,e.apply_symm_apply]
    exact law_base _ _ _
  have eq : pullback g = e.symm.sublocales :=
    Observable.coframe_ext (coframe_pullback g) (IsCoframeMap.of_iso e.symm.sublocales)
      fun x => (pullback_openSub g x).trans (e.symm.sublocales_open x).symm
  rw [pullback_comp,eq]

theorem erase (p : Exact) :
    ∃ b : X →σ X, (∀ u, (μ) (b u) = (μ) u) ∧
      RemovesExactly b p.val.val ∧ Function.Surjective (pullback b) := by
  obtain ⟨u,h⟩ := p.property
  obtain ⟨E,a,_,c,l,t⟩ := nested_cover μ p.val.property zero_lt_one u fun i =>
    h.le.trans (SigmaSublocale.iInf_le _ i)
  have e : p.val.val = SigmaSublocale.iInf fun i => openSub (E i) :=
    le_antisymm l ((SigmaSublocale.le_iInf _ _ fun i =>
      (SigmaSublocale.iInf_le _ i).trans (openSub_mono (t i))).trans h.ge)
  let s := requests μ E Set.univ
  let f := base random_fitted s
  have d : RemovesExactly f p.val.val := by
    rw [e]
    exact decisions_exact μ random_fitted randomValuation_faithful a c
  have o : Function.Surjective (pullback f) :=
    nested_onto μ random_fitted a ((d _).mpr e.ge)
  obtain ⟨b,r,g,j⟩ := observed_map s
  refine ⟨b,r,fun Z => ?_,fun Z => ?_⟩
  · rw [j,← g.map_bot,g.injective.eq_iff]
    exact d Z
  obtain ⟨W,rfl⟩ := g.surjective Z
  obtain ⟨A,rfl⟩ := o W
  exact ⟨A,j A⟩

end CantorSpace.NullPieces
end
