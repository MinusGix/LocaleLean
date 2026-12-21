/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanDefect

/-! # A qualitative test for the Boolean extension theorem

The test asks only for a positive difference of opens in every
positive countable meet of complemented regions. No approximation
tolerance is required. The key to sufficiency is that any jump has
an envelope with the same price and no positive interior.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale (openSub_inf openSub_mono rel_iff_restrictions)
variable (μ : FiniteLaw X)

theorem price_slice {a b : X} (l : b ≤ a) :
    μ.price (openSub a ⊓ closedSub b) + μ b = μ a := by
  have d := (closedSub_isCompl_openSub b).disjoint.mono_left
    (inf_le_right (a := openSub a))
  rw [← μ.price_open b,← μ.price_disjoint d,sup_inf_right,
    sup_eq_left.mpr (openSub_mono l),(closedSub_isCompl_openSub b).sup_eq_top,
    inf_top_eq,price_open]

theorem positive_slice {a b : X} (l : b ≤ a) :
    0 < μ.price (openSub a ⊓ closedSub b) ↔ μ b < μ a := by
  rw [← μ.price_slice l]
  exact (ENNReal.add_lt_add_iff_right (μ.ne_top b)).symm.trans (by rw [zero_add])

theorem slice_of_not_full {A : SigmaSublocale X} (n : μ.price A ≠ μ ⊤) :
    ∃ a b : X, b ≤ a ∧ μ b < μ a ∧ Disjoint (openSub a ⊓ closedSub b) A := by
  have miss : ¬ μ.carrier ≤ A := mt full_iff.mpr n
  by_contra! bad
  apply miss
  intro x y h
  have one (u v : X) (e : A.rel u v) : μ u = μ (u ⊓ v) := by
    apply le_antisymm _ (μ.mono inf_le_left)
    by_contra! lt
    apply bad u (u ⊓ v) inf_le_left lt
    have eq := (rel_iff_restrictions _ _ _).mp (A.inf_congr (A.refl u) e)
    rw [inf_idem] at eq
    rw [disjoint_comm,disjoint_iff,← inf_assoc,eq]
    exact ((openSub_isCompl_closedSub _).disjoint.mono_left inf_le_right).eq_bot
  apply (μ.carrier_rel x y).mpr
  exact ⟨one _ _ h,by rw [inf_comm]; exact one _ _ (A.symm h)⟩

def PositiveCuts : Prop :=
  ∀ c : ℕ → SigmaSublocale X, (∀ n, IsComplemented (c n)) →
    0 < μ.price (⨅ i, c i) →
      ∃ a b : X, b ≤ a ∧ μ b < μ a ∧ openSub a ⊓ closedSub b ≤ ⨅ i, c i

theorem positiveCuts_of_boolean (h : μ.BooleanContinuity) : μ.PositiveCuts := by
  intro c k pos
  choose d e using k
  have l := complement_cost h.on_opens e
  have ne : μ.price (σSup d) ≠ μ ⊤ := by
    intro eq
    rw [BooleanContinuity.apply,eq] at l
    exact pos.ne' ((ENNReal.add_left_inj (μ.ne_top ⊤)).mp (l.trans (zero_add _).symm))
  obtain ⟨C,t,ge,lt⟩ := μ.price_approx (lt_of_le_of_ne
    ((μ.price_mono le_top).trans μ.price_top.le) ne)
  obtain ⟨a,b,p,q,s⟩ := μ.slice_of_not_full lt.ne
  exact ⟨a,b,p,q,le_iInf fun i => (e i).le_left_iff.mpr
    (s.mono_right ((le_σSup d i).trans ge))⟩


/-- A positive countable meet contains a positive difference iff the
Boolean price has no jump at any countable join. -/
theorem boolean_iff_positiveCuts : μ.BooleanContinuity ↔ μ.PositiveCuts := by
  refine ⟨μ.positiveCuts_of_boolean,fun h => μ.boolean_iff_overlap.mpr ?_⟩
  intro c d _ _ k
  let T := overlap c d
  obtain ⟨v,t,l,e⟩ := μ.envelope T
  let w (n) := d n ⊓ v n
  have cl (n) : IsComplemented (w n) :=
    ⟨_,(k n).symm.inf_sup (Split.choose (t n)).pair⟩
  have s : T ≤ ⨅ n, w n := le_iInf fun n => le_inf (inf_le_right.trans (iInf_le d n))
    (l.trans (iInf_le v n))
  by_contra bad
  obtain ⟨a,b,le,lt,sub⟩ := h w cl (lt_of_lt_of_le (pos_iff_ne_zero.mpr bad) (μ.price_mono s))
  let C := openSub a ⊓ closedSub b
  have comp : IsCompl C (closedSub a ⊔ openSub b) :=
    (openSub_isCompl_closedSub a).inf_sup (closedSub_isCompl_openSub b)
  have miss : Disjoint T C := by
    apply comp.le_right_iff.mp
    refine inf_le_left.trans (σSup_le _ _ fun n => comp.le_right_iff.mpr ?_)
    exact (k n).disjoint.mono_right ((sub.trans (iInf_le w n)).trans inf_le_left)
  have bound : T ⊔ C ≤ ⨅ n, v n :=
    sup_le l (le_iInf fun n => (sub.trans (iInf_le w n)).trans inf_le_right)
  have z := μ.price_mono bound
  rw [μ.price_disjoint miss,e] at z
  have r : μ.price C ≤ 0 := (ENNReal.add_le_add_iff_left (μ.price_ne_top T)).mp
    (z.trans (add_zero _).ge)
  exact ((μ.positive_slice le).mpr lt).not_ge r

end SigmaValuation.FiniteLaw
end
