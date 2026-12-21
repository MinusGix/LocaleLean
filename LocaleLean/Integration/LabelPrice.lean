/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionCore
import LocaleLean.Integration.TaskRefinements

/-! # Single-label solutions and the price of a label

One price in the unit interval can disclose a natural number with
exactly the same reports. The value at n is 1/(n+1). A least solution
even among these labels is automatically least among all observers.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u

namespace Search

/-- Every real function on the discrete naturals is continuous. -/
def display (f : ℕ → ℝ) : C (Set ℕ) where
  toFun W := {n | pointOfReal (f n) W}
  map_inf' U V := by
    ext n
    exact Iff.of_eq ((pointOfReal (f n)).map_inf U V)
  map_top' := by ext n; exact Iff.of_eq (pointOfReal (f n)).map_top
  map_bot' := by ext n; exact Iff.of_eq (pointOfReal (f n)).map_bot
  map_σSup' W := by
    ext n
    change pointOfReal (f n) (σSup W) ↔ n ∈ ⋃ i, {k | pointOfReal (f k) (W i)}
    rw [SigmaFrameHom.map_σSup, Point.σSup_prop_iff, Set.mem_iUnion]
    rfl

variable {B : Type u} [SigmaFrame B] (a : Set ℕ →σ B)

theorem display_mono {f g : ℕ → ℝ} (le : f ≤ g) :
    C.AnLE' (a.comp (display f)) (a.comp (display g)) := by
  constructor
  · intro p
    apply a.monotone
    intro n h
    change pointOfReal (f n) (upperRay p) at h
    change pointOfReal (g n) (upperRay p)
    rw [pointOfReal_upperRay] at h ⊢
    exact h.trans_le (le n)
  intro p
  apply a.monotone
  intro n h
  change pointOfReal (g n) (lowerRay p) at h
  change pointOfReal (f n) (lowerRay p)
  rw [pointOfReal_lowerRay] at h ⊢
  exact (le n).trans_lt h

theorem display_const (r : ℝ) : a.comp (display (fun _ => r)) = C.ofReal r := by
  ext W
  change a {n : ℕ | pointOfReal r W} = propEmbed B (pointOfReal r W)
  by_cases h : pointOfReal r W
  · simp only [h, Set.ofPred_true, propEmbed_true]
    exact a.map_top
  simp only [h, Set.ofPred_false, propEmbed_false]
  exact a.map_bot

def code (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

theorem code_anti : StrictAnti code := by
  intro i j lt
  unfold code
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ lt)

theorem code_cell (n : ℕ) : ∃ W, display code W = {n} := by
  obtain ⟨p, lp, hp⟩ := exists_rat_btwn (code_anti (Nat.lt_succ_self n))
  have hi : ∃ q : ℚ, code n < q ∧ ∀ k < n, (q : ℝ) < code k := by
    cases n with
    | zero => exact ⟨2, by norm_num [code], fun k lt => (Nat.not_lt_zero k lt).elim⟩
    | succ m =>
      obtain ⟨q, l, h⟩ := exists_rat_btwn (code_anti (Nat.lt_succ_self m))
      exact ⟨q, l, fun k lt => h.trans_le (code_anti.antitone (Nat.le_of_lt_succ lt))⟩
  obtain ⟨q, l, h⟩ := hi
  refine ⟨gen p q, ?_⟩
  ext i
  change pointOfReal (code i) (gen p q) ↔ i = n
  rw [pointOfReal_gen]
  refine ⟨fun t => ?_, by rintro rfl; exact ⟨hp, l⟩⟩
  rcases lt_trichotomy i n with lt | e | gt
  · exact (t.2.not_ge (h i lt).le).elim
  · exact e
  exact (t.1.not_ge ((code_anti.antitone gt).trans lp.le)).elim

theorem code_bounds : ∃ F : NonnegFunction B,
    F.toLower ≤ 1 ∧ F.toC = a.comp (display code) := by
  have lo := display_mono a (show (fun _ => (0 : ℝ)) ≤ code from
    fun i => by dsimp [code]; positivity)
  have hi := display_mono a (show code ≤ fun _ => (1 : ℝ) from fun i =>
    (code_anti.antitone (Nat.zero_le i)).trans (by norm_num [code]))
  rw [display_const] at lo hi
  exact ⟨⟨_, lo⟩, lower_bound_one hi, rfl⟩

end Search

variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) {P S : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Encoding an integer as a price loses no tests and adds none. -/
theorem label_price (a : Set ℕ →σ H) :
    ∃ x : L¹ₗ μ, UnitPrice fit x ∧ price fit x = a.comp (Search.display Search.code) ∧
      labelReports J a = priceReports fit (fun _ : Unit => x) := by
  obtain ⟨F, bound, e⟩ := Search.code_bounds a
  have fin : LayerIntegrable (mass μ fit) F.toC := by
    rw [LayerIntegrable, abs_nonnegFunction]
    exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact (mass μ fit).measure_ne_top _)
      (layerIntegral_mono _ bound)
  obtain ⟨x, hx, _⟩ := (exists_price_iff fit _).mpr fin
  have eq := hx.trans e
  refine ⟨x, ⟨F, bound, hx⟩, eq, le_antisymm ?_ ?_⟩
  · apply label_le J a ((priceReports_refinement fit _).family fit)
    intro n
    obtain ⟨W, w⟩ := Search.code_cell n
    have cell : price fit x W = a {n} := by rw [eq, SigmaFrameHom.comp_apply, w]
    rw [← cell]
    exact Test.read () W
  apply priceReports_le fit (generated_family _ _)
  intro _ W
  rw [eq]
  exact subset_generated _ _ ⟨_, rfl⟩

namespace EventTask

theorem least_prices_iff (down : IsLowerSet P) :
    (∃ S, IsLeast {S | PriceGenerated fit S ∧ Solves P S} S) ↔
      Solves P (priceCore fit (traces J P)) :=
  least_in_class J (hull_boolean fit) down {S | PriceGenerated fit S}
    (fun _ h => (PriceGenerated.refinement fit h).family fit)
    (fun _ h => h.decisions.prices fit) (priceCore_greatest fit (trace_family J P))

theorem least_decisions_iff (down : IsLowerSet P) :
    (∃ S, IsLeast {S | DecisionGenerated J S ∧ Solves P S} S) ↔
      Solves P (decisionCore J (traces J P)) :=
  least_in_class J (hull_boolean fit) down {S | DecisionGenerated J S}
    (fun _ h => h.1) (fun _ h => h.decisions) (decisionCore_greatest (trace_family J P))

theorem solvable_by_label (down : IsLowerSet P) :
    Solves P Set.univ ↔ ∃ T, ByLabel J P T := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.solves.mono (Set.subset_univ _)⟩
  obtain ⟨W, cov, good⟩ := h
  obtain ⟨T, ok, _⟩ := isolate_label J (hull_boolean fit) down ⟨W, cov, good⟩ (good 0).2
  exact ⟨T, ok⟩

theorem solvable_by_price (down : IsLowerSet P) :
    Solves P Set.univ ↔ ∃ x : L¹ₗ μ, UnitPrice fit x ∧
      Solves P (priceReports fit (fun _ : Unit => x)) := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h.mono (Set.subset_univ _)⟩
  obtain ⟨S, ok⟩ := (solvable_by_label fit down).mp h
  have s := ok.solves
  obtain ⟨a, rfl, _⟩ := ok
  obtain ⟨x, unit, _, eq⟩ := label_price fit a
  exact ⟨x, unit, eq ▸ s⟩

/-- Any least solution drawn from a class including the one-label
solutions is least even without that restriction. -/
theorem least_unrestricted (down : IsLowerSet P) (allowed : Set (Set H))
    (valid : ∀ S ∈ allowed, Refinement μ fit S)
    (labels : ∀ S, ByLabel J P S → S ∈ allowed)
    (least : IsLeast {S | S ∈ allowed ∧ Solves P S} S) :
    IsLeast {T | Refinement μ fit T ∧ Solves P T} S := by
  obtain ⟨⟨h, ok⟩, le⟩ := least
  refine ⟨⟨valid _ h, ok⟩, fun {T} t F f => forced (t.1.family fit) t.2 ?_⟩
  exact (traces_by_labels J (hull_boolean fit) down (ok.mono (Set.subset_univ _)) F).mpr
    fun A a => le (a := A) ⟨labels A a, a.solves⟩ f

end EventTask
end
end LocaleLean.Integration
