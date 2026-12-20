/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityLogic

/-! # Decomposing a probability into fair halves

If a complemented cut, or an open cut, splits a probability, the
larger part contains at least half the mass. Normalize this part and
keep the excess in the other half. One of the halves decides the test
with probability zero or one.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section
namespace ProbabilityLaw
variable {L : Type*} [SigmaCompleteLattice L]
variable {p q : ProbabilityLaw L}

/-- Every probability is the midpoint of two probabilities, one
of which makes this test certain or impossible. -/
def Decisive (u : L) :=
  ∀ p : ProbabilityLaw L, ∃ q r, mix q r = p ∧ (q u = 0 ∨ q u = 1)

private theorem halve {a b : SigmaValuation L} (sum : ∀ x, a x + b x = p x)
    (large : b ⊤ ≤ a ⊤) :
    ∃ q r, mix q r = p ∧ ∀ x, (a x = 0 → q x = 0) ∧ (a x = a ⊤ → q x = 1) := by
  have s : a ⊤ + b ⊤ = 1 := (sum _).trans p.top
  have fin : a.IsFiniteValuation :=
    ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq s)⟩
  have t : 1 ≤ a ⊤ * 2 := by
    rw [mul_two]
    exact s.ge.trans (add_le_add le_rfl large)
  have nz : a ⊤ ≠ 0 := by
    intro k
    rw [k,zero_mul] at t
    exact one_ne_zero (bot_unique t)
  let q : ProbabilityLaw L := ⟨a.normalize,a.normalize_probability nz⟩
  let c := (a ⊤)⁻¹
  have l : c ≤ 2 := (ENNReal.inv_le_iff_le_mul (fun _ => nz) (by simp)).mpr t
  let d := (a.times (2 - c)).plus (b.times 2)
  have eq (x) : q x + d x = p x * 2 := by
    change c * a x + ((2 - c) * a x + 2 * b x) = _
    rw [← add_assoc,← add_mul,add_tsub_cancel_of_le l,← mul_add,sum,mul_comm]
  have one : d ⊤ = 1 := by
    have k := eq ⊤
    rw [q.top,p.top,one_mul] at k
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp
      (k.trans (show (2 : ℝ≥0∞) = 1 + 1 by norm_num))
  refine ⟨q,⟨d,⟨one⟩⟩,ProbabilityLaw.ext fun x => ?_,fun x => ⟨a.normalize_zero.mpr,?_⟩⟩
  · change (q x + d x) * 2⁻¹ = p x
    rw [eq,mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]
  intro k
  change c * a x = 1
  rw [k]
  exact q.top

theorem decisive_of_split (u : L) (split : ∀ p : ProbabilityLaw L,
    ∃ a b : SigmaValuation L, (∀ x, a x + b x = p x) ∧ a u = 0 ∧ b u = b ⊤) :
    Decisive u := by
  intro p
  obtain ⟨a,b,s,z,t⟩ := split p
  rcases le_total (b ⊤) (a ⊤) with h|h
  · obtain ⟨q,r,e,m⟩ := halve s h
    exact ⟨q,r,e,Or.inl ((m u).1 z)⟩
  obtain ⟨q,r,e,m⟩ := halve (fun x => (add_comm (b x) (a x)).trans (s x)) h
  exact ⟨q,r,e,Or.inr ((m u).2 t)⟩

theorem decisive_open {X : Type*} [SigmaFrame X] (u : X) : Decisive u := by
  apply decisive_of_split
  intro p
  refine ⟨p.val.restrictClosed u,p.val.restrict u,p.val.restrictClosed_add u,?_,?_⟩
  · rw [restrictClosed_apply,inf_idem,tsub_self]
  rw [restrict_apply,restrict_apply,inf_idem,inf_top_eq]

theorem decisive_complemented {M : Type*} [Order.Coframe M] {u : M}
    (c : IsComplemented u) : Decisive u := by
  obtain ⟨v,k⟩ := c
  apply decisive_of_split
  intro p
  refine ⟨p.val.cut k.symm,p.val.cut k,p.val.cut_add k.symm,?_,?_⟩
  · rw [cut_apply,k.inf_eq_bot,p.val.map_bot]
  rw [cut_apply,cut_apply,inf_idem,top_inf_eq]

end ProbabilityLaw
end
