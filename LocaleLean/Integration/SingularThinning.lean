/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularClopens

/-! # An intersection of singular carriers contains no nonempty Gδ

Work in the faithful quotient of just one of the two laws. Apply
thinning there and take the join of the selected tests back on the
original logic. This avoids assuming that the original laws are faithful.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration SigmaSublocale

theorem Singular.survives (s : ν.Singular μ) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) (a : A ≤ μ.carrier)
    (g : A.IsGDelta) (n : A ≠ ⊥) :
    ∃ u : X, ν.carrier ≤ openSub u ∧ ¬ A ≤ openSub u := by
  obtain ⟨C,cheap,full⟩ := s.separating_sequence base
  obtain ⟨U,e⟩ := g
  let π := Quotient.mkHom μ.carrier
  let Y := SigmaSublocale.iInf fun i => openSub (π (U i))
  have eq : comap μ.carrier Y = A :=
    (comap_gdelta μ.carrier U).trans (by rw [← e,inf_eq_right.mpr a])
  have ne : Y ≠ ⊥ := fun t => n (eq.symm.trans ((comap_bot_iff _ _).mpr t))
  have d : Y.IsGDelta := ⟨π ∘ U,rfl⟩
  let ρ : SigmaValuation μ.carrier.Quotient := Conditioning.Reduction.mass μ.val
  have : ρ.IsFiniteValuation := inferInstanceAs
    ((Conditioning.Reduction.mass μ.val).IsFiniteValuation)
  have f : Random.IsFaithful ρ := Conditioning.Reduction.faithful μ.val
  obtain ⟨v,h,m⟩ := Thinning.avoidance ρ f (fun i => π (C i).elt)
    (fun i => ⟨_,((C i).map π).isCompl'⟩) cheap (basis.quotient μ.carrier) ne d
  choose j late covered using h
  let u := σSup fun i => (C (j i)).elt
  have t : ν u = ν ⊤ := full u fun i => ⟨j i,late i,le_σSup (fun k => (C (j k)).elt) i⟩
  refine ⟨u,full_iff.mp ((ν.price_open _).trans t),fun l => m ?_⟩
  have r := (comap_le_open _ _ u).mp (eq.le.trans l)
  apply r.trans
  apply openSub_mono
  change π u ≤ v
  unfold u
  rw [π.map_σSup]
  exact σSup_le _ _ covered

/-- The surviving part may itself be taken to be an exact test. -/
theorem Singular.exact_remainder (s : ν.Singular μ) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) (a : A ≤ μ.carrier)
    (g : A.IsGDelta) (n : A ≠ ⊥) :
    ∃ B ≤ A, B ≠ ⊥ ∧ B.IsGDelta ∧ Disjoint B ν.carrier := by
  obtain ⟨u,k,t⟩ := s.survives base basis a g n
  have h := openSub_isCompl_closedSub u
  have l := Frame.IsLindelofElem.of_isCompl_of_isLindelof h.symm.dual
    isLindelof_sigmaSublocale_dual
  exact ⟨A ⊓ closedSub u,inf_le_left,fun e => t (h.le_left_iff.mpr (disjoint_iff.mpr e)),
    (gdelta_iff_dual_lindelof (Conditioning.fitted_of_clopens base) _).mpr
      (g.dual_lindelof.sup l),h.symm.disjoint.mono inf_le_right k⟩

theorem Singular.no_gdelta (s : ν.Singular μ) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X)
    (a : A ≤ μ.carrier ⊓ ν.carrier) (g : A.IsGDelta) : A = ⊥ := by
  by_contra n
  obtain ⟨_,r,t⟩ := s.survives base basis (a.trans inf_le_left) g n
  exact t (a.trans (inf_le_right.trans r))

end SigmaValuation.FiniteLaw
end
