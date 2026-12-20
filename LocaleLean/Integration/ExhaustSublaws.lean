/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PositiveRegions

/-! # Countably exhausting a family of sublaws

Take an available piece with at least half the currently available
supremal mass. The filtered limit of the remainders contains no further
nonzero piece. Prices on all regions pass through the series at once.
-/

open scoped ENNReal
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ ν : FiniteLaw X}

theorem price_filtered {ι : Type*} [Nonempty ι] {f : ι → FiniteLaw X}
    (d : Directed (· ≥ ·) f) (A : SigmaSublocale X) :
    (filtered f d).price A = ⨅ i, (f i).price A := by
  let t := filtered f d
  refine le_antisymm (le_iInf fun i => le_iff_prices.mp (filtered_le d i) A) ?_
  apply (ENNReal.add_le_add_iff_right (t.ne_top ⊤)).mp
  unfold t
  rw [filtered_apply,ENNReal.add_iInf (a := (filtered f d).price A)]
  apply le_iInf
  intro i
  have e (u : FiniteLaw X) (l : t + u = f i) :
      (f i).price A + t ⊤ ≤ t.price A + f i ⊤ := by
    rw [← l,price_add,add_apply,add_assoc,add_comm (u.price A)]
    exact add_le_add_right (add_le_add_right (u.price_bound A) _) _
  exact (add_le_add_left (iInf_le (fun j => (f j).price A) i) _).trans
    (e _ (sum_diff (filtered_le d i)))

theorem price_sub (h : μ ≤ ν) (A : SigmaSublocale X) :
    (difference h).price A = ν.price A - μ.price A := by
  symm
  apply ENNReal.sub_eq_of_eq_add (μ.price_ne_top _)
  rw [add_comm,← price_add,sum_diff]

variable (P : FiniteLaw X → Prop) (zero : P 0)
include zero

private theorem choose_piece (ν : FiniteLaw X) : ∃ s r : FiniteLaw X,
    P s ∧ s + r = ν ∧ ∀ u, P u → u ≤ ν → u ⊤ / 2 ≤ s ⊤ := by
  let T := {a : ℝ≥0∞ | ∃ u : FiniteLaw X, P u ∧ u ≤ ν ∧ u ⊤ = a}
  have l : sSup T ≤ ν ⊤ := sSup_le (by
    rintro _ ⟨u,_,k,rfl⟩
    exact eval_le k ⊤)
  obtain ⟨s,m,k,r⟩ : ∃ s : FiniteLaw X, P s ∧ s ≤ ν ∧ sSup T / 2 ≤ s ⊤ := by
    by_cases z : sSup T = 0
    · exact ⟨0,zero,bot_le,by simp [z]⟩
    obtain ⟨t,⟨s,m,k,rfl⟩,p⟩ := lt_sSup_iff.mp
      (ENNReal.half_lt_self z (ne_top_of_le_ne_top (ν.ne_top _) l))
    exact ⟨s,m,k,p.le⟩
  refine ⟨s,difference k,m,sum_diff k,fun u v g => le_trans ?_ r⟩
  exact ENNReal.div_le_div_right (le_sSup (show u ⊤ ∈ T from ⟨u,v,g,rfl⟩)) _

theorem exhaust (ν : FiniteLaw X) :
    ∃ ρ τ : FiniteLaw X, ∃ f : ℕ → FiniteLaw X, ρ + τ = ν ∧ (∀ n, P (f n)) ∧
      (∀ A, ρ.price A = ∑' n, (f n).price A) ∧ (∀ u, P u → u ≤ τ → u = 0) := by
  choose s t m e k using choose_piece P zero
  let r : ℕ → FiniteLaw X := Nat.rec ν (fun _ a => t a)
  let f := s ∘ r
  have step (n) : f n + r (n+1) = r n := e _
  have down : Antitone r := antitone_nat_of_succ_le fun n => le_iff_exists.mpr
    ⟨f n,(add_comm _ _).trans (step n)⟩
  let τ := filtered r down.directed_ge
  have low (n) : τ ≤ r n := filtered_le down.directed_ge n
  have sub : τ ≤ ν := low 0
  refine ⟨difference sub,τ,f,(add_comm _ _).trans (sum_diff sub),fun _ => m _,?_,?_⟩
  · intro A
    have prefix_sum (n) :
        (∑ i ∈ Finset.range n, (f i).price A) + (r n).price A = ν.price A := by
      induction n with
      | zero => rw [Finset.sum_range_zero,zero_add]; rfl
      | succ n ih => rw [Finset.sum_range_succ,add_assoc,← price_add,step,ih]
    rw [price_sub,price_filtered,ENNReal.sub_iInf,ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr fun n => ENNReal.sub_eq_of_eq_add ((r n).price_ne_top _) (prefix_sum n).symm
  intro u a b
  have pos : u ⊤ / 2 + τ ⊤ ≤ τ ⊤ :=
    le_iInf fun n => (add_le_add (k _ u a (b.trans (low n))) (eval_le (low (n+1)) ⊤)).trans_eq
      (congrArg (fun w : FiniteLaw X => w ⊤) (step n))
  have z := (ENNReal.add_le_add_iff_right (τ.ne_top ⊤)).mp (pos.trans_eq (zero_add _).symm)
  exact eq_zero_of_top (Classical.byContradiction fun h => (ENNReal.half_pos h).not_ge z)

end SigmaValuation.FiniteLaw
end
