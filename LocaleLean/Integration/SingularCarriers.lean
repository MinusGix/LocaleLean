/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LawSeries
import LocaleLean.Integration.CountableCarriers

/-! # When singularity is witnessed by one null region

Every singular law splits into a countable sum of laws with null
carriers. Exact singular support for all singular laws is equivalent
to closure of these carriers under countable joins. Neither condition
is imposed in the Lebesgue decomposition.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

theorem Singular.of_carrier (z : μ.price ν.carrier = 0) : ν.Singular μ :=
  fun _ l k => price_zero_iff.mp z _ k (carrier_mono l)

theorem Singular.of_part (z : μ.price A = 0) (ν : FiniteLaw X) : (ν.part A).Singular μ :=
  of_carrier (bot_unique ((μ.price_mono (ν.part_carrier A)).trans_eq z))

theorem singular_iff_series :
    ν.Singular μ ↔ ∃ f : ℕ → FiniteLaw X, ν.IsSeries f ∧ ∀ n, μ.price (f n).carrier = 0 := by
  refine ⟨fun h => ?_,fun ⟨_,s,k⟩ => s.singular.mpr fun n => Singular.of_carrier (k n)⟩
  have z : μ.price (0 : FiniteLaw X).carrier = 0 := by
    have e : (0 : FiniteLaw X).carrier = ⊥ :=
      bot_unique (carrier_le.mpr fun _ _ _ => rfl)
    rw [e,price_bot]
  obtain ⟨ρ,τ,f,e,k,s,r⟩ := exhaust (fun u => μ.price u.carrier = 0) z ν
  have l : τ ≤ ν := le_iff_exists.mpr ⟨_,(add_comm _ _).trans e⟩
  have a : τ ⊤ = 0 := by
    by_contra n
    obtain ⟨A,m,p⟩ := (h.down l).approx (pos_iff_ne_zero.mpr n)
    exact p.ne' (congrArg (fun t : FiniteLaw X => t ⊤) (r (τ.part A)
      (bot_unique ((μ.price_mono (τ.part_carrier A)).trans_eq m)) (τ.part_le A)))
  rw [eq_zero_of_top a,add_zero] at e
  exact ⟨f,e ▸ IsSeries.of_prices s,k⟩

theorem carrier_scale (ν : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0) :
    (ν.scale r fin).carrier = ν.carrier := by
  refine le_antisymm (ν.carrier_scale_le _) ?_
  simpa only [unscale ν fin pos] using
    (ν.scale r fin).carrier_scale_le (ENNReal.inv_ne_top.mpr pos)

/-- The positive reweighting used for joins of carriers is a law series. -/
theorem combine_series (f : ℕ → FiniteLaw X) :
    (combine f).IsSeries (fun i => (f i).scale _ (weight_fin f i)) := fun _ => rfl

theorem combine_null (f : ℕ → FiniteLaw X) (A : SigmaSublocale X) :
    (combine f).price A = 0 ↔ ∀ i, (f i).price A = 0 := by
  rw [(combine_series f).null]
  exact forall_congr' fun i => by
    rw [price_scale _ _ (weight_pos f i),mul_eq_zero,or_iff_right (weight_pos f i)]

def ExactSingularity (μ : FiniteLaw X) :=
  ∀ ν : FiniteLaw X, ν.Singular μ → μ.price ν.carrier = 0

theorem exactSingularity_iff :
    μ.ExactSingularity ↔ ∀ f : ℕ → FiniteLaw X,
      (∀ n, μ.price (f n).carrier = 0) → μ.price (⨆ n, (f n).carrier) = 0 := by
  constructor
  · intro h f k
    rw [← carrier_combine]
    apply h _ (singular_iff_series.mpr ⟨_,combine_series f,?_⟩)
    exact fun n => by rw [carrier_scale _ _ (weight_pos f n),k]
  intro h ν k
  obtain ⟨f,m,e⟩ := singular_iff_series.mp k
  rw [m.carrier_eq]
  exact h _ e

theorem BooleanContinuity.exact (c : μ.BooleanContinuity) : μ.ExactSingularity := by
  apply exactSingularity_iff.mpr
  intro f z
  exact c.extension.zeros_closed _ (Set.range_subset_iff.mpr z) (Set.countable_range _)

end SigmaValuation.FiniteLaw
end
