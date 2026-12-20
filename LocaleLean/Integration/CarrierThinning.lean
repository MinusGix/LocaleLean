/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularThinning
import LocaleLean.Integration.BoundaryExact

/-! # Separating a regular intersection from a singular carrier

Work in the quotient carrying the first law. Cover almost all
the second law by arbitrarily cheap clopens for the first law.
A suitable subsequence leaves a nonempty part of the intersection
and has full price for the second law. Returning to the ambient
lattice gives a closed cut disjoint from the second carrier.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order SigmaSublocale RegularAvoidance
variable {ι : Type*} [Nonempty ι] [Countable ι]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X

include g b

theorem Singular.survives_meet (s : ν.Singular μ)
    (R : ι → L) (k : ∀ i, ￢￢(R i) = R i)
    (l : ∀ i, R i ≤ μ.carrier) (n : (⨅ i, R i) ≠ ⊥) :
    ∃ u, ν.carrier ≤ openSub u ∧ ¬ (⨅ i, R i) ≤ openSub u := by
  obtain ⟨C,cheap,full⟩ := s.separating_sequence g
  let π := Quotient.mkHom μ.carrier
  let Y := pullback π (⨅ i, R i)
  have z : (⨅ i, R i) ≤ μ.carrier :=
    (_root_.iInf_le _ (Classical.arbitrary ι)).trans (l _)
  have eq : comap μ.carrier Y = ⨅ i, R i :=
    (comap_pullback _ _).trans (inf_eq_left.mpr z)
  have ne : Y ≠ ⊥ := fun t => n (eq.symm.trans ((comap_bot_iff _ _).mpr t))
  let p : SigmaValuation μ.carrier.Quotient := Conditioning.Reduction.mass μ.val
  have : p.IsFiniteValuation := inferInstanceAs
    ((Conditioning.Reduction.mass μ.val).IsFiniteValuation)
  have f : Random.IsFaithful p := Conditioning.Reduction.faithful μ.val
  obtain ⟨v,h,m⟩ := avoid_sequence f (g.quotient _) (b.quotient _)
    (regular_meet_in R k l) ne (fun i => (C i).map π) cheap
  choose j late covered using h
  let u := σSup fun i => (C (j i)).elt
  have t : ν u = ν ⊤ := full u fun i => ⟨j i,late i,le_σSup (fun k => (C (j k)).elt) i⟩
  refine ⟨u,full_iff.mp ((ν.price_open _).trans t),fun a => m ?_⟩
  refine ((comap_le_open μ.carrier Y u).mp (eq.le.trans a)).trans (openSub_mono ?_)
  change π u ≤ v
  unfold u
  rw [π.map_σSup]
  exact σSup_le _ _ covered

variable (f : Random.IsFaithful μ.val)
include f

theorem separate_meet {W : L} (r : ￢￢W = W)
    (R : ι → L) (k : ∀ i, ￢￢(R i) = R i) (l : ∀ i, R i ≤ W)
    (n : (⨅ i, R i) ≠ ⊥) :
    ∃ u, closedSub u ≤ W ∧ ((⨅ i, R i) ⊓ closedSub u) ≠ ⊥ := by
  have v := UniversalExtension.fitted (Conditioning.fitted_of_clopens g)
  have p := Band.controls_of_universal v f
  let U := Band.ofRegion W
  have d : U.support = W := (Band.support_region f v W).trans r
  have s := Band.mem_compl.mp (Uᶜ.belongs μ) _ (U.belongs μ)
  obtain ⟨u,a,m⟩ := s.survives_meet g b R k
    (fun i => (l i).trans (d.ge.trans (Band.support_restrict p U).le)) n
  have e : ￢W ≤ openSub u := by
    rw [← d,← Band.support_compl f v,Band.support_restrict p]
    exact a
  exact ⟨u,(closedSub_isCompl_openSub _).disjoint.mono_right e |>.le_of_codisjoint
    codisjoint_hnot_left,fun z =>
      m ((openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr z))⟩

theorem meet_not_in_supplement {W : L} (r : ￢￢W = W)
    (R : ι → L) (k : ∀ i, ￢￢(R i) = R i) (l : ∀ i, R i ≤ W)
    (t : (⨅ i, R i) ≤ ￢W) : (⨅ i, R i) = ⊥ := by
  by_contra n
  obtain ⟨u,sub,m⟩ := separate_meet g b f r R k l n
  have v := hnot_le_hnot sub
  rw [(closedSub_isCompl_openSub _).hnot_eq] at v
  exact m ((openSub_isCompl_closedSub _).disjoint.mono_left (t.trans v)).eq_bot

end SigmaValuation.FiniteLaw
end
