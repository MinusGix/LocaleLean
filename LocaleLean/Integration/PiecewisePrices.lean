/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PiecewiseIsomorphism

/-! # Pricing the pieces of a partition

The sum formula works for arbitrary region valuations. Only the
reduction to relative open prices needs fittedness and finiteness.
-/

open Order SigmaCompleteLattice SigmaValuation

theorem SigmaValuation.disjoint_sum {M : Type*} [Coframe M] (ρ : SigmaValuation M)
    (f : ℕ → M) (d : Pairwise (fun i j => Disjoint (f i) (f j))) :
    ρ (⨆ n, f n) = ∑' n, ρ (f n) := by
  change ρ (σSup f) = _
  rw [σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono f),ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Disjoint (f n) (partialSup f n) := Finset.disjoint_sup_right.mpr
      fun _ m => d (Finset.mem_range.mp m).ne'
    rw [partialSup_succ,ρ.map_sup_of_disjoint h.eq_bot,Finset.sum_range_succ,ih,add_comm]

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}
namespace RegionPartition
variable {s : ℕ → SigmaSublocale X} {t : ℕ → SigmaSublocale Y}
  (p : RegionPartition s) (q : RegionPartition t)
  (f : ∀ i, (t i).Quotient ≃o (s i).Quotient)

theorem project_comap (Z : SigmaSublocale A.Quotient) :
    pullback (Quotient.mkHom A) (comap A Z) = Z := by
  apply comap_inj
  rw [comap_pullback,inf_eq_left.mpr (comap_le _ _)]

include p in
theorem off_piece {i j : ℕ} (h : i ≠ j) (Z : SigmaSublocale (s i).Quotient) :
    project s j (comap (s i) Z) = ⊥ := by
  rw [← comap_bot_iff (s j),project,comap_pullback]
  exact ((p.disjoint h).mono_left (comap_le _ _)).eq_bot

theorem pasteIso_comap (i : ℕ) (Z : SigmaSublocale (t i).Quotient) :
    p.pasteIso q f (comap (t i) Z) = comap (s i) ((f i).sublocales Z) := by
  apply p.ext
  intro j
  rw [p.pasteIso_project]
  by_cases k : i = j
  · subst j
    rw [project,project,project_comap,project_comap]
  rw [q.off_piece k,p.off_piece k,OrderIso.map_bot]

include p in
theorem prices (ρ : SigmaValuation (SigmaSublocale X)) (Z : L) :
    ρ Z = ∑' i, ρ (comap (s i) (project s i Z)) := by
  simp only [project,comap_pullback]
  exact (congrArg ρ (p.join Z)).trans (ρ.disjoint_sum _ fun _ _ m =>
    (p.disjoint m).mono inf_le_right inf_le_right)

theorem pasteIso_prices (ρ : SigmaValuation (SigmaSublocale X))
    (τ : SigmaValuation (SigmaSublocale Y)) :
    (∀ Z, ρ (p.pasteIso q f Z) = τ Z) ↔ ∀ i Z,
      ρ (comap (s i) ((f i).sublocales Z)) = τ (comap (t i) Z) := by
  constructor
  · intro h i Z
    rw [← p.pasteIso_comap q f,h]
  intro k Z
  rw [p.prices,q.prices]
  exact tsum_congr fun i => by rw [p.pasteIso_project,k]

theorem measured_iff (ν : SigmaValuation Y) (fx : IsFitted X) (fy : IsFitted Y) :
    (∀ Z, μ.outerSub (p.pasteIso q f Z) = ν.outerSub Z) ↔
      ∀ i u, Random.onSublocale μ fx (s i) (f i u) = Random.onSublocale ν fy (t i) u := by
  refine (p.pasteIso_prices q f (μ.outerSubValuation fx) (ν.outerSubValuation fy)).trans ?_
  apply forall_congr'
  intro i
  have k := (Random.onSublocale μ fx (s i)).outer_agree_iff (Conditioning.fitted_quotient fx _)
    (f i).sublocales (Conditioning.fitted_quotient fy _) (Random.onSublocale ν fy (t i))
  simp only [OrderIso.sublocales_open,SigmaValuation.outerSub_openSub,
    Random.onSublocale_outer] at k
  exact k

end RegionPartition
end SigmaSublocale
end
