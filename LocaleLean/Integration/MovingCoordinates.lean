/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinReindex
import LocaleLean.Integration.FiniteResolution

/-! # A finite law is fair in every coordinate it can move arbitrarily far

Use uniform finite resolution for events arbitrary in all other
coordinates. One unbounded orbit suffices for its own coordinates.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)

variable {ν : SigmaValuation X}

theorem flip_empty (u : X) : flip ∅ u = u := by
  induction u using SigmaSublocale.Quotient.inductionOn
  rename_i V
  change randomMap _ = randomMap _
  apply congrArg randomMap
  ext x
  change bits ∅ x ∈ V ↔ x ∈ V
  rw [show bits ∅ x = x from funext fun i => by simp [bits_apply]]

theorem flip_insert {i : ℕ} {s : Set ℕ} (h : i ∉ s) (u : X) :
    flip (insert i s) u = flip {i} (flip s u) := by
  induction u using SigmaSublocale.Quotient.inductionOn
  rename_i V
  change randomMap _ = randomMap _
  apply congrArg randomMap
  ext x
  change bits (insert i s) x ∈ V ↔ bits s (bits {i} x) ∈ V
  have t : bits (insert i s) x = bits s (bits {i} x) := by
    funext j
    by_cases k : j = i
    · subst j
      simp [bits_apply,h]
    rw [bits_apply,bits_apply,bits_apply,ite_eq_right (show j ∉ ({i} : Set ℕ) from k)]
    by_cases l : j ∈ s
    · rw [ite_eq_left (Set.mem_insert_of_mem _ l),ite_eq_left l]
    rw [ite_eq_right (show j ∉ insert i s from fun p => p.elim k l),ite_eq_right l]
  rw [t]

theorem fair_of_individual_flips (one : ν ⊤ = 1) (k : ∀ i u, ν (flip {i} u) = ν u) :
    ν = μ := by
  apply flip_invariant one
  intro s fin u
  induction s, fin using Set.Finite.induction_on with
  | empty => rw [flip_empty]
  | insert h _ ih => rw [flip_insert h,k,ih]

def Mobile (ν : SigmaValuation X) (i : ℕ) : Prop :=
  ∀ n : ℕ, ∃ e : Equiv.Perm ℕ, n ≤ e i ∧ ∀ u, ν (perm e u) = ν u

theorem Mobile.flip [IsFiniteValuation ν] {i : ℕ} (m : Mobile ν i) (u : X) :
    ν (Toggle.flip {i} u) = ν u := by
  have ac : Random.ran ν ≤ Random.ran (μ) :=
    le_top.trans_eq ((Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful).symm
  apply ObservationFiltration.eq_of_each_stage coinReports_generate random_fitted ac
  intro n
  obtain ⟨e,h,k⟩ := m n
  refine ⟨_,_,(k _).symm,(k _).symm,fun w => ?_⟩
  let C := randomMap (prefixCylinder (n := n) w).elt
  have r : Toggle.flip (e '' {i}) C = C := by
    rw [Set.image_singleton]
    exact fixed_prefix _ w fun _ q => Nat.ne_of_lt (q.trans_le h)
  rw [perm_flip]
  change (μ) (C ⊓ _) = (μ) (C ⊓ _)
  conv_lhs => rw [← r,← SigmaFrameHom.map_inf,flip_mass]

theorem mobile_fair [IsFiniteValuation ν] (one : ν ⊤ = 1)
    (h : ∀ i, Mobile ν i) : ν = μ :=
  fair_of_individual_flips one (fun i => (h i).flip)

end Coordinates
end CantorSpace.NullPieces
end
