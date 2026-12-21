/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierDecisions
import LocaleLean.Integration.VisibleRegions

/-! # A lower bound on the number of regular factors

Each disjoint event in a finite family of supports containing
a nonzero intersection requires a different factor. First
refine each input event by all the decisions, then use thinning
to exclude an omitted label.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {ι κ : Type*} [Nonempty ι] [Finite ι] [Finite κ]
  (f : Random.IsFaithful μ.val)
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X

include f in
theorem support_regular (u : UniversalExtension X) (U : Band X) :
    ￢￢U.support = U.support :=
  (support_region f u _).symm.trans (congrArg support (region_support f u U))

include f g b

theorem factors_hit (R : ι → Band X) (n : (⨅ i, (R i).support) ≠ ⊥) (U : Band X)
    (l : (⨅ i, (R i).support) ≤ U.support) :
    ∃ i, ¬ R i ≤ Uᶜ := by
  by_contra! h
  have v := UniversalExtension.fitted (Conditioning.fitted_of_clopens g)
  apply n
  apply meet_not_in_supplement g b f (support_regular f v Uᶜ)
    (fun i => (R i).support) (fun i => support_regular f v _) (fun i => support_mono (h i))
  rwa [← support_compl f v,compl_compl]

theorem needs_factors (U : κ → Band X) (p : Pairwise (fun i j => Disjoint (U i) (U j)))
    (h : RegularMeet ι A) (n : A ≠ ⊥) (l : ∀ j, A ≤ (U j).support) :
    ∃ w : κ → ι, Function.Injective w := by
  obtain ⟨T,r,rfl⟩ := h
  have u := UniversalExtension.fitted (Conditioning.fitted_of_clopens g)
  let R i := ofRegion (T i)
  have e : (⨅ i, (R i).support) = ⨅ i, T i := iInf_congr fun i =>
    (support_region f u (T i)).trans (r i)
  obtain ⟨V,a,t,d⟩ := refine_finite R (e.symm ▸ n) U
  have sub : (⨅ i, (V i).support) ≤ ⨅ i, T i :=
    le_trans (iInf_mono (fun i => support_mono (a i))) e.le
  choose w miss using fun j => factors_hit f g b V t (U j) (sub.trans (l j))
  refine ⟨w,fun i j m => ?_⟩
  by_contra q
  have k := (d i (w i)).resolve_right (miss i)
  exact miss j (m ▸ k.trans (le_compl_iff_disjoint_right.mpr (p q)))

theorem disjoint_bound [Fintype ι] [Fintype κ] (U : κ → Band X)
    (p : Pairwise (fun i j => Disjoint (U i) (U j))) (h : Fintype.card ι < Fintype.card κ) :
    (⨅ j, (U j).support) ∈ withoutMeets ι L := by
  intro Y l k
  by_contra n
  obtain ⟨w,m⟩ := needs_factors f g b U p k n (fun j => l.trans (iInf_le _ j))
  exact h.not_ge (Fintype.card_le_of_injective w m)

end Band
end SigmaValuation.FiniteLaw
end
