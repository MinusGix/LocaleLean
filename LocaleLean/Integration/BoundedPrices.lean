/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalizePrice
import LocaleLean.Reals.Evaluation

/-! # Bounded recodings of price acquisitions

One fixed increasing embedding into (0,1) turns every integrable
price into a bounded one with exactly the same tests. This also
lets one restrict arbitrary families of prices to a cozero patch
and strictly weaken removals without increasing the index set.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals LowerFunction EventTask
open SigmaSublocale (IsFitted openSub)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X]

/-- A real embedding induces a surjection on real opens. -/
theorem unit_transform :
    ∃ e : C Reals, Function.Surjective e ∧ C.AnLE' 0 e ∧ C.AnLE' e 1 := by
  let f (x : ℝ) := Real.exp x / (1 + Real.exp x)
  have pos (x : ℝ) : 0 < 1 + Real.exp x := by positivity
  have cont : Continuous f :=
    Real.continuous_exp.div (continuous_const.add Real.continuous_exp) (fun x => (pos x).ne')
  have mono : StrictMono f := by
    intro x y lt
    apply (div_lt_div_iff₀ (pos x) (pos y)).mpr
    linarith only [Real.exp_lt_exp.mpr lt]
  have emb := mono.isEmbedding_of_ordConnected (isPreconnected_range cont).ordConnected
  obtain ⟨e, eq⟩ := factors_through_range (h := C.ofContinuous f cont)
    toOpens_injective (fun W _ => toOpens_surjective W)
  have reflects {A B : Reals} (h : toOpens A ≤ toOpens B) : A ≤ B :=
    realsEquivOpens.le_iff_le.mp h
  have below : C.AnLE' 0 (C.ofContinuous f cont) := by
    rw [C.anLE'_iff_evaluate_le]
    intro x
    rw [C.evaluate_zero, C.evaluate_ofContinuous]
    exact (div_pos (Real.exp_pos x) (pos x)).le
  have above : C.AnLE' (C.ofContinuous f cont) 1 := by
    rw [C.anLE'_iff_evaluate_le]
    intro x
    rw [C.one_def, C.evaluate_ofReal, C.evaluate_ofContinuous]
    exact (div_le_one (pos x)).mpr (by linarith)
  have z (V) : toOpens ((0 : C Reals) V) = (0 : C _) V :=
    congrArg (fun g : C _ => g V) (C.pullback_ofReal toOpens 0)
  have o (V) : toOpens ((1 : C Reals) V) = (1 : C _) V :=
    congrArg (fun g : C _ => g V) (C.pullback_ofReal toOpens 1)
  refine ⟨e, ?_, ⟨fun q => reflects ?_, fun q => reflects ?_⟩,
    ⟨fun q => reflects ?_, fun q => reflects ?_⟩⟩
  · intro V
    obtain ⟨T, op, inv⟩ := emb.isInducing.isOpen_iff.mp (toOpens V).isOpen
    obtain ⟨W, hw⟩ := toOpens_surjective ⟨T, op⟩
    refine ⟨W, toOpens_injective ?_⟩
    rw [eq]
    apply SetLike.coe_injective
    change f ⁻¹' (toOpens W : Set ℝ) = _
    rw [hw]
    exact inv
  · rw [z, eq]; exact below.1 q
  · rw [eq, z]; exact below.2 q
  · rw [eq, o]; exact above.1 q
  rw [o, eq]; exact above.2 q

private theorem comp_const (g : C X) (x : ℝ) (V : Reals) :
    g ((C.ofReal x : C Reals) V) = (C.ofReal x : C X) V := by
  simp only [C.ofReal_apply]
  split
  · exact g.map_top
  exact g.map_bot

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X) {ι : Type v}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem unit_recoding (x : ι → L¹ₗ μ) :
    ∃ t : ι → L¹ₗ μ, (∀ i, UnitPrice fit (t i) ∧
      Set.range (price fit (t i)) = Set.range (price fit (x i))) ∧
      priceReports fit t = priceReports fit x := by
  obtain ⟨e, onto, z, o⟩ := unit_transform
  have aux (i : ι) : ∃ y, UnitPrice fit y ∧
      Set.range (price fit y) = Set.range (price fit (x i)) := by
    let g := price fit (x i)
    have nonneg : C.AnLE' 0 (g.comp e) := by
      rw [C.zero_def]
      exact ⟨fun q => (comp_const g 0 _).ge.trans (g.monotone (z.1 q)),
        fun q => (g.monotone (z.2 q)).trans (comp_const g 0 _).le⟩
    let F : NonnegFunction H := ⟨_, nonneg⟩
    have bound : F.toLower ≤ 1 := by
      apply lower_bound_one
      rw [C.one_def]
      exact ⟨fun q => (g.monotone (o.1 q)).trans (comp_const g 1 _).le,
        fun q => (comp_const g 1 _).ge.trans (g.monotone (o.2 q))⟩
    have fin : LayerIntegrable (mass μ fit) F.toC := by
      rw [LayerIntegrable, abs_nonnegFunction]
      exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact (mass μ fit).measure_ne_top _)
        (layerIntegral_mono _ bound)
    obtain ⟨y, eq, _⟩ := (exists_price_iff fit _).mpr fin
    refine ⟨y, ⟨F, bound, eq⟩, ?_⟩
    rw [eq]
    apply Set.Subset.antisymm
    · rintro _ ⟨V, rfl⟩
      exact ⟨e V, rfl⟩
    rintro _ ⟨V, rfl⟩
    obtain ⟨W, rfl⟩ := onto V
    exact ⟨W, rfl⟩
  choose t ht using aux
  refine ⟨t, ht, le_antisymm (priceReports_le fit ((priceReports_refinement fit x).family fit) ?_)
    (priceReports_le fit ((priceReports_refinement fit t).family fit) ?_)⟩
  · intro i V
    obtain ⟨W, eq⟩ := (ht i).2.le (Set.mem_range_self V)
    rw [← eq]
    exact Test.read i W
  intro i V
  obtain ⟨W, eq⟩ := (ht i).2.ge (Set.mem_range_self V)
  rw [← eq]
  exact Test.read i W

theorem localize_family_prices (x : ι → L¹ₗ μ) {U : X} (cz : IsCozero U) :
    ∃ t : ι → L¹ₗ μ, (∀ i, UnitPrice fit (t i)) ∧
      priceReports fit t = localize (priceReports fit x) U := by
  obtain ⟨s, hs, eq⟩ := unit_recoding fit x
  obtain ⟨_, _, _, t, ht, e⟩ := localize_prices s (fun i => (hs i).1) cz
  exact ⟨t, fun i => (ht i).1, e.trans (congrArg (fun S => localize S U) eq)⟩

variable [IsRegularσFrame X] {Z : SigmaSublocale X}

/-- The same number of price readings suffices after a strict weakening.
All previous removals within the chosen neighbourhood are retained. -/
theorem weaken_prices (x : ι → L¹ₗ μ) (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (live : ¬ Disjoint (Random.ran μ) Z)
    (h : Removes J Z (priceReports fit x)) :
    ∃ U, Z ≤ openSub U ∧ ∃ t : ι → L¹ₗ μ, (∀ i, UnitPrice fit (t i)) ∧
      priceReports fit t ⊂ priceReports fit x ∧ ∀ Y, Removes J Y (priceReports fit t) ↔
        Removes J Y (priceReports fit x) ∧
          Y ⊓ Random.ran μ ≤ openSub U := by
  obtain ⟨U, cov, sub⟩ := localize_strict basis null live h
  obtain ⟨t, ht, et⟩ := localize_family_prices fit x (IsRegularσFrame.cozero U)
  refine ⟨U, cov, t, ht, by rw [et]; exact sub, fun Y => ?_⟩
  rw [et, localize_removes ((priceReports_refinement fit x).family fit)]

theorem weaken_prices_exact (x : ι → L¹ₗ μ) (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (live : ¬ Disjoint (Random.ran μ) Z)
    (h : RemovesExactly J Z (priceReports fit x)) :
    ∃ t : ι → L¹ₗ μ, (∀ i, UnitPrice fit (t i)) ∧
      priceReports fit t ⊂ priceReports fit x ∧ RemovesExactly J Z (priceReports fit t) := by
  obtain ⟨U, cov, t, ht, sub, e⟩ := weaken_prices fit x basis null live ((h Z).mpr le_rfl)
  refine ⟨t, ht, sub, fun Y => ?_⟩
  rw [e, h]
  exact and_iff_left_of_imp fun le => inf_le_left.trans (le.trans cov)

end
end LocaleLean.Integration.Conditioning
