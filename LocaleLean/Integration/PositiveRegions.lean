/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierTransport
import LocaleLean.Integration.ExtensionCone

/-! # Positive regions for a difference of finite laws

Minimize a region subject to a positive lower bound on the excess of
one Boolean price over another. The minimum need not be unique. On
every minimal region the excess is a positive law with full carrier.
The argument uses filtered meets, never continuity on increasing joins.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]
  {μ ν : FiniteLaw X} {A B C : SigmaSublocale X} {d : ℝ≥0∞}

theorem price_sum_compl (μ : FiniteLaw X) (h : IsCompl A B) :
    μ.price A + μ.price B = μ ⊤ := by
  rw [price_modular,h.sup_eq_top,h.inf_eq_bot,price_top,price_bot,add_zero]

/-- An inclusion-minimal region realizing a prescribed price gap. -/
def MinimalGap (μ ν : FiniteLaw X) (d : ℝ≥0∞) (A : SigmaSublocale X) :=
  Minimal (fun B => μ.price B + d ≤ ν.price B) A

theorem minimal_gap (k : μ.price A + d ≤ ν.price A) :
    ∃ B ≤ A, MinimalGap μ ν d B := by
  let S := {B | μ.price B + d ≤ ν.price B}
  refine zorn_ge_nonempty₀ S ?_ A k
  intro c s chain C m
  refine ⟨sInf c,?_,fun _ b => sInf_le b⟩
  change μ.price (sInf c) + d ≤ ν.price (sInf c)
  rw [ν.price_cocontinuous c chain.directedOn ⟨C,m⟩]
  exact le_iInf fun B => le_iInf fun b =>
    (add_le_add_left (μ.price_mono (sInf_le b)) _).trans (s b)

namespace MinimalGap
variable (h : MinimalGap μ ν d A)
include h

theorem bound : μ.price A + d ≤ ν.price A := h.1

theorem on_complemented (k : IsCompl B C) :
    (μ.part A).price B ≤ (ν.part A).price B := by
  by_contra! bad
  have step : μ.price (A ⊓ C) + d ≤ ν.price (A ⊓ C) := by
    rw [← price_part,← price_part]
    apply (ENNReal.add_le_add_iff_left ((ν.part A).price_ne_top B)).mp
    rw [← add_assoc,price_sum_compl _ k]
    refine (add_le_add_left (add_le_add_left bad.le _) _).trans ?_
    rw [price_sum_compl _ k]
    exact h.bound
  have e := Minimal.eq_of_le h step inf_le_left
  have z : A ⊓ B = ⊥ := bot_unique (k.disjoint.symm.mono_left
    (inf_eq_left.mp e) |>.le_bot)
  rw [price_part μ,z,price_bot] at bad
  exact bad.not_ge zero_le

theorem domination : μ.part A ≤ ν.part A := by
  apply le_iff_prices.mpr
  intro B
  by_contra! l
  obtain ⟨C,m,s,t⟩ := (ν.part A).price_approx l
  obtain ⟨D,c,_⟩ := m.complement
  exact t.not_ge (((μ.part A).price_mono s).trans (h.on_complemented c))

theorem carrier : (difference h.domination).carrier = A := by
  let w := difference h.domination
  have e : μ.part A + w = ν.part A := sum_diff h.domination
  have l : w ≤ ν.part A := le_iff_exists.mpr ⟨μ.part A,(add_comm _ _).trans e⟩
  have s : w.carrier ≤ A := (carrier_mono l).trans (ν.part_carrier _)
  have k : d ≤ w ⊤ := by
    apply (ENNReal.add_le_add_iff_left ((μ.part A).ne_top ⊤)).mp
    rw [← add_apply,e]
    exact h.bound
  apply Minimal.eq_of_le h _ s
  have u := congrArg (fun t : FiniteLaw X => t.price w.carrier) e
  rw [price_add,price_part,price_part,inf_eq_right.mpr s,carrier_price] at u
  exact (add_le_add_right k _).trans_eq u

end MinimalGap

theorem positive_region (k : μ.price A < ν.price A) :
    ∃ B ≤ A, μ.part B ≤ ν.part B ∧
      μ.price B + (ν.price A - μ.price A) ≤ ν.price B := by
  obtain ⟨B,s,h⟩ := minimal_gap (add_tsub_cancel_of_le k.le).le
  exact ⟨B,s,h.domination,h.bound⟩

end SigmaValuation.FiniteLaw
end
