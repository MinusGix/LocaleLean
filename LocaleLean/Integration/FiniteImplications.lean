/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ImplicationSequences

/-! # A criterion using only the original σ-frame and its prices

Read a sequence of implications uᵢ ⇒ vᵢ. Compute the cost of each
finite initial segment by recursion on the original law. If the costs
are bounded away from zero, demand a single positive difference of
opens satisfying all implications. This is exactly Boolean continuity.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale (conditionRegion condition_compl countable_conditions slice_condition)

variable (μ : FiniteLaw X) (u v : ℕ → X)

/-- The cost of x subject to the first n implications. -/
def remaining : ℕ → X → ℝ≥0∞
  | 0, x => μ x
  | n+1, x => remaining n x - (remaining n (x ⊓ u n) - remaining n (x ⊓ u n ⊓ v n))

/-- No region lattice or extension occurs in the test. -/
def ImplicationTest : Prop :=
  ∀ u v : ℕ → X, (∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n, δ ≤ μ.remaining u v n ⊤) →
    ∃ a b : X, b ≤ a ∧ μ b < μ a ∧ ∀ n, a ⊓ u n ≤ b ⊔ v n

theorem condition_price (a b : X) :
    μ.price (conditionRegion a b) = μ ⊤ - (μ a - μ (a ⊓ b)) := by
  have e := condition_compl a b
  have k := μ.price_disjoint e.disjoint
  rw [e.sup_eq_top,price_top,← μ.price_part,price_closed,part_open,part_open,inf_top_eq] at k
  exact (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top (μ.ne_top a) tsub_le_self) k).symm

theorem part_condition (a b x : X) :
    μ.part (conditionRegion a b) x = μ x - (μ (x ⊓ a) - μ (x ⊓ a ⊓ b)) := by
  rw [← price_cut,inf_comm,← price_part,condition_price,part_open,part_open,part_open,
    inf_top_eq,inf_assoc]

/-- The region defined by the first n constraints. -/
def prefixRegion : ℕ → SigmaSublocale X
  | 0 => ⊤
  | n+1 => prefixRegion n ⊓ conditionRegion (u n) (v n)

theorem prefix_anti : Antitone (prefixRegion u v) :=
  antitone_nat_of_succ_le fun _ => inf_le_left

theorem remaining_eq (n : ℕ) (x : X) :
    μ.remaining u v n x = μ.part (prefixRegion u v n) x := by
  induction n generalizing x with
  | zero => rw [remaining,prefixRegion,part_top]
  | succ n ih =>
    rw [remaining,prefixRegion,← part_part,part_condition,ih,ih,ih]

theorem meet_prefix :
    (⨅ n, prefixRegion u v n) = ⨅ n, conditionRegion (u n) (v n) := by
  refine le_antisymm (le_iInf fun n => (iInf_le _ (n+1)).trans inf_le_right)
    (le_iInf fun n => ?_)
  induction n with
  | zero => exact le_top
  | succ n ih => exact le_inf ih (iInf_le _ n)

theorem limit_price :
    μ.price (⨅ n, conditionRegion (u n) (v n)) = ⨅ n, μ.remaining u v n ⊤ := by
  have k : Directed (· ≥ ·) (prefixRegion u v) :=
    fun i j => ⟨max i j,prefix_anti u v (le_max_left _ _),prefix_anti u v (le_max_right _ _)⟩
  rw [← meet_prefix,price,part_iInf_apply _ k]
  exact iInf_congr fun n => (μ.remaining_eq u v n ⊤).symm

theorem positive_iff_uniform :
    0 < μ.price (⨅ n, conditionRegion (u n) (v n)) ↔
      ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n, δ ≤ μ.remaining u v n ⊤ := by
  rw [limit_price]
  exact ⟨fun pos => ⟨_,pos,fun n => iInf_le _ n⟩,
    fun ⟨_,pos,h⟩ => lt_of_lt_of_le pos (le_iInf h)⟩

theorem boolean_iff_implications : μ.BooleanContinuity ↔ μ.ImplicationTest := by
  rw [μ.boolean_iff_positiveCuts]
  constructor
  · intro h s t cost
    obtain ⟨a,b,l,p,q⟩ := h (fun n => conditionRegion (s n) (t n))
      (fun _ => ⟨_,condition_compl _ _⟩) ((μ.positive_iff_uniform s t).mpr cost)
    exact ⟨a,b,l,p,fun n => (slice_condition _ _ _ _).mp (q.trans (iInf_le _ n))⟩
  intro h c k pos
  obtain ⟨s,t,e⟩ := countable_conditions k
  rw [e,μ.positive_iff_uniform] at pos
  obtain ⟨a,b,l,p,q⟩ := h s t pos
  rw [e]
  exact ⟨a,b,l,p,le_iInf fun n => (slice_condition _ _ _ _).mpr (q n)⟩

theorem extension_iff_implications (faith : Random.IsFaithful μ.val) :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val) ↔ μ.ImplicationTest :=
  (faithful_iff_extension faith).symm.trans μ.boolean_iff_implications

end SigmaValuation.FiniteLaw
end
