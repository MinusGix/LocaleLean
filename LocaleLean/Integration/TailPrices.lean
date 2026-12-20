/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailWeights

/-! # Which observable laws on the tail chain extend?

The price of a tail must equal the sum of the ordinary weights
in that tail. This still holds when the limit has positive price.
A law on opens extends exactly when the infimum of the tail prices
is either zero or infinite.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace TailOpens
noncomputable section
open SigmaSublocale (kernel openSub closedSub)

theorem tail_anti : Antitone tail := fun _ _ l => tail_le.mpr l

theorem tail_zero : tail 0 = ⊤ := top_unique fun i _ => Nat.zero_le (OrderDual.ofDual i)

theorem exists_tail {a : Opens} (h : a ≠ ⊥) : ∃ i, a = tail i := by
  classical
  have e := contains_tail h
  refine ⟨Nat.find e,le_antisymm ?_ (Nat.find_spec e)⟩
  intro i m
  exact Nat.find_min' e (tail_le.mpr m : tail (OrderDual.ofDual i) ≤ a)

theorem ext {μ ν : SigmaValuation Opens} (h : ∀ n, μ (tail n) = ν (tail n)) : μ = ν := by
  apply SigmaValuation.ext
  intro a
  by_cases b : a = ⊥
  · simp [b]
  obtain ⟨n,rfl⟩ := exists_tail b
  exact h n

def tailPoint (n k : ℕ) : OnePoint ℕ := (k+n : ℕ)

theorem tailPoint_inj (n) : Function.Injective (tailPoint n) := fun _ _ e =>
  Nat.add_right_cancel (OnePoint.coe_injective e)

theorem tail_eq (n) : atoms.hull (Set.range (tailPoint n)) = openSub (tail n) := by
  refine le_antisymm (atoms.hull_le.mpr ?_) (le_iff.mpr ⟨?_,?_⟩)
  · rintro _ ⟨i,rfl⟩
    exact (tail_hit _ n).mpr (Nat.le_add_left _ _)
  · intro i l
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le ((tail_hit i n).mp l)
    rw [e,add_comm]
    exact atoms.subset (Set.mem_range_self k : tailPoint n k ∈ Set.range (tailPoint n))
  intro _
  by_contra miss
  obtain ⟨k,l⟩ := missing_iff.mp miss
  have d : dot (k+n) ≤ initial k :=
    atoms.hull_le.mp l (Set.mem_range_self k : tailPoint n k ∈ Set.range (tailPoint n))
  exact (Nat.not_lt_of_ge (Nat.le_add_right k n)) ((dot_initial _ _).mp d)

variable (ρ : SigmaValuation Region) (μ : SigmaValuation Opens)

theorem tail_sum (n : ℕ) : ρ.onOpens (tail n) = ∑' k, ρ (dot (k+n)) := by
  change ρ (openSub _) = _
  rw [← tail_eq,atoms.countable_sum ρ (Set.countable_range _),
    AtomicPresentation.cost,← tsum_subtype,tsum_range _ (tailPoint_inj n)]
  rfl

theorem split (n : ℕ) :
    ρ.onOpens (tail n) = ρ (dot n) + ρ.onOpens (tail (n+1)) := by
  have eq : openSub (tail n) = dot n ⊔ openSub (tail (n+1)) := by
    apply le_antisymm
    · apply le_iff.mpr
      constructor
      · intro i l
        rw [atom_or (dot_atom i),tail_hit,dot_le_dot]
        have := (tail_hit i n).mp l
        omega
      exact fun _ => (star_tail _).trans le_sup_right
    exact sup_le ((tail_hit n n).mpr le_rfl)
      (SigmaSublocale.openSub_mono (tail_anti (Nat.le_succ _)))
  have d : dot n ⊓ openSub (tail (n+1)) = ⊥ :=
    ((dot_atom n).le_iff.mp inf_le_left).resolve_right
      fun e => Nat.not_succ_le_self n ((tail_hit n _).mp (e.ge.trans inf_le_right))
  change ρ (openSub _) = _
  rw [eq,ρ.map_sup_of_disjoint d]
  rfl

def residual (μ : SigmaValuation Opens) := ⨅ n, μ (tail n)

theorem residual_zero {n} (h : ρ.onOpens (tail n) ≠ ∞) : residual ρ.onOpens = 0 := by
  rw [tail_sum] at h
  apply bot_unique
  refine ge_of_tendsto' (ENNReal.tendsto_sum_nat_add (fun i => ρ (dot (i+n))) h) fun k => ?_
  apply iInf_le_of_le (k+n)
  rw [tail_sum]
  simp only [Nat.add_assoc,le_refl]

theorem star_zero {n} (h : ρ.onOpens (tail n) ≠ ∞) : ρ star = 0 := by
  refine bot_unique ((show ρ star ≤ residual ρ.onOpens from ?_).trans (residual_zero ρ h).le)
  exact le_iInf fun i => ρ.mono (star_tail i)

theorem residual_infinite : residual μ = ∞ ↔ ∀ i, μ (tail i) = ∞ :=
  ⟨fun h i => top_unique (h.ge.trans (iInf_le _ i)),fun l => top_unique (le_iInf fun i =>
    (l i).ge)⟩

theorem extend_zero_iff (zero : residual μ = 0) :
    ρ.onOpens = μ ↔ ∀ n, μ (tail n) = ρ (dot n) + μ (tail (n+1)) := by
  refine ⟨fun e => e ▸ split ρ,fun step => ext fun n => ?_⟩
  let s (k : ℕ) := ∑ i ∈ Finset.range k, ρ (dot (i+n))
  have e (k) : s k + μ (tail (k+n)) = μ (tail n) := by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have eq : s (k+1) = s k + ρ (dot (k+n)) := Finset.sum_range_succ _ _
      rw [eq,add_assoc,Nat.succ_add,← step]
      exact ih
  rw [tail_sum,ENNReal.tsum_eq_iSup_nat]
  change (⨆ k, s k) = _
  apply le_antisymm (iSup_le fun k => le_self_add.trans_eq (e k))
  have t : μ (tail n) - residual μ ≤ ⨆ k, s k := by
    rw [residual,ENNReal.sub_iInf]
    apply iSup_le
    intro k
    refine le_iSup_of_le k (tsub_le_iff_right.mpr ?_)
    exact (e k).ge.trans (add_le_add le_rfl (μ.mono (tail_anti (Nat.le_add_right k n))))
  rwa [zero,tsub_zero] at t

def stableLaw (w : ℕ → ℝ≥0∞) : SigmaValuation Region :=
  ((admissible_iff (OnePoint.rec (C := fun _ => ℝ≥0∞) 0 w)).mpr (Or.inl rfl)).law

theorem stableLaw_dot (w : ℕ → ℝ≥0∞) (n) : stableLaw w (dot n) = w n :=
  AtomicPresentation.Admissible.at_pt _ (n : OnePoint ℕ)

theorem stableLaw_star (w : ℕ → ℝ≥0∞) : stableLaw w star = 0 :=
  AtomicPresentation.Admissible.at_pt _ endPt

theorem existence_zero (h : residual μ = 0) :
    (stableLaw (fun i => μ (tail i) - μ (tail (i+1)))).onOpens = μ := by
  apply (extend_zero_iff _ μ h).mpr
  intro n
  rw [stableLaw_dot]
  exact (tsub_add_cancel_of_le (μ.mono (tail_anti (Nat.le_succ _)))).symm

def counting (t : ℝ≥0∞) : SigmaValuation Region :=
  ((admissible_iff (OnePoint.rec (C := fun _ => ℝ≥0∞) t (fun _ => 1))).mpr
    (Or.inr ⟨1,one_pos,0,fun _ _ => le_rfl⟩)).law

theorem counting_dot (t : ℝ≥0∞) (n) : counting t (dot n) = 1 :=
  AtomicPresentation.Admissible.at_pt _ (n : OnePoint ℕ)

theorem counting_star (t : ℝ≥0∞) : counting t star = t :=
  AtomicPresentation.Admissible.at_pt _ endPt

theorem counting_tail (t : ℝ≥0∞) (n) : (counting t).onOpens (tail n) = ∞ := by
  rw [tail_sum]
  simp_rw [counting_dot]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem existence_infinite (h : residual μ = ∞) (t) : (counting t).onOpens = μ :=
  ext fun i => (counting_tail t i).trans (((residual_infinite _).mp h i).symm)

theorem extension_iff :
    (∃ ν : SigmaValuation Region, ν.onOpens = μ) ↔ residual μ = 0 ∨ residual μ = ∞ := by
  refine ⟨?_,fun h => h.elim (fun z => ⟨_,existence_zero μ z⟩)
    (fun e => ⟨_,existence_infinite μ e 0⟩)⟩
  rintro ⟨ν,rfl⟩
  by_cases e : ∀ i, ν.onOpens (tail i) = ∞
  · exact Or.inr ((residual_infinite _).mpr e)
  obtain ⟨n,h⟩ := not_forall.mp e
  exact Or.inl (residual_zero _ h)

end
end TailOpens
