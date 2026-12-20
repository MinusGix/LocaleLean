/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityEquiv
import LocaleLean.Integration.AtomicProbability

/-! # Countable mixtures defined using only midpoints

The equation r(n) = mix(p(n), r(n+1)) has a unique solution on
probability laws. Midpoint-preserving maps respect it automatically.
Faces closed under these countable mixtures are described without
a topology, a σ-algebra, or any operation beyond the midpoint.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E} {Z : Set D} {W : Set E}

def Chain (m : D → D → D) (p r : ℕ → D) := ∀ i, r i = m (p i) (r (i+1))

theorem Chain.map {p r : ℕ → D} (c : Chain m p r) {F : D → E}
    (h : ∀ u v, F (m u v) = n (F u) (F v)) : Chain n (F ∘ p) (F ∘ r) :=
  fun i => (congrArg F (c i)).trans (h _ _)

/-- Face condition with closure under countably many fair splits. -/
structure CountableFace (m : D → D → D) (Z : Set D) : Prop where
  split : ∀ p q, m p q ∈ Z ↔ p ∈ Z ∧ q ∈ Z
  limit : ∀ p r, Chain m p r → (∀ i, p i ∈ Z) → r 0 ∈ Z

theorem CountableFace.pre {F : D → E} (a : CountableFace n W)
    (h : ∀ u v, F (m u v) = n (F u) (F v)) : CountableFace m (F ⁻¹' W) :=
  ⟨fun u v => by simp only [Set.mem_preimage,h,a.split],
    fun _ _ c k => a.limit _ _ (c.map h) k⟩

/-- A bounded affine score is fixed on a chain by its component values. -/
theorem chain_unique {p r s : ℕ → D} (a : Chain m p r) (b : Chain m p s)
    {f : D → ℝ} (h : Score m Z f) (i) : f (r i) ≤ f (s i) := by
  have step (j k : ℕ) : f (r j) ≤ f (s j) + (2⁻¹ : ℝ) ^ k := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero]
      exact (h.range _).2.trans (le_add_of_nonneg_left (h.range _).1)
    | succ k ih =>
      rw [a j,b j,h.affine,h.affine,pow_succ]
      linarith [ih (j+1)]
  by_contra! l
  obtain ⟨k,u⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr l) (by norm_num : (2⁻¹ : ℝ) < 1)
  linarith [step i k]

end NullMixtures

namespace ProbabilityLaw
open RowOpens
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  (p : ℕ → ProbabilityLaw L)

def series (j : ℕ) : ProbabilityLaw L :=
  ⟨geometric (fun i => (p (j+i)).val),inferInstance⟩

theorem series_apply (j) (x : L) : series p j x = ∑' i, weight i * p (j+i) x := rfl

theorem series_chain : Chain mix p (series p) := by
  intro j
  apply ext
  intro x
  rw [mix_apply,series_apply,series_apply,tsum_eq_zero_add' CompleteLattice.summable,
    add_mul,← ENNReal.tsum_mul_right]
  congr 1
  · simp [weight,mul_comm]
  apply tsum_congr
  intro i
  rw [show j + (i+1) = j+1+i by omega]
  unfold weight
  rw [pow_succ]
  ac_rfl

theorem series_unique {r : ℕ → ProbabilityLaw L} (c : Chain mix p r) : r = series p := by
  funext i
  apply ext
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' ((r i).val.measure_ne_top _)
    ((series p i).val.measure_ne_top _)).mp
  exact le_antisymm (chain_unique c (series_chain p) (price_score x) _)
    (chain_unique (series_chain p) c (price_score x) _)

theorem map_series {F : ProbabilityLaw L → ProbabilityLaw M}
    (h : ∀ u v, F (mix u v) = mix (F u) (F v)) : F ∘ series p = series (F ∘ p) :=
  series_unique _ ((series_chain p).map h)

theorem series_zero (x : L) : series p 0 x = 0 ↔ ∀ i, p i x = 0 := by
  rw [series_apply,tsum_eq_zero_iff]
  exact forall_congr' fun i => by simp [weight]

theorem zero_face (x : L) : CountableFace mix (zeroSet x) where
  split p q := mix_zero p q x
  limit p r c h := by rw [series_unique p c]; exact (series_zero p x).mpr h

end ProbabilityLaw
end
