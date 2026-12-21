/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperRecognition

/-! # Composition of upper interval presentations and their markings -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M) (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (r : IsRare A)
local notation "q" => quotient (le_top (a := A)) e
local notation "h" => coframe (le_top (a := A)) e
variable {N : Type*} [Coframe N] {T : M} (y : Set.Icc T ⊤ ≃o N)
local notation "K" => Subtype.val (OrderIso.symm e T)
local notation "g" => quotient (le_top (a := T)) y
local notation "m" => coframe (le_top (a := T)) y

theorem at_base : q K = T := by
  rw [quotient,Function.comp_apply,intervalProjection_fixed,e.apply_symm_apply]

theorem sub_base (x : L) : q x ≤ T ↔ x ≤ K := by
  conv_lhs => rw [← at_base e (T := T)]
  rw [comparison le_top e,inf_top_eq,sup_eq_right.mpr (e.symm T).property.1]

theorem stacked : IntervalComparison K ⊤ (g ∘ q) := by
  intro x z
  rw [Function.comp_apply,Function.comp_apply,comparison le_top y,inf_top_eq,inf_top_eq]
  have l : q K = T := at_base e
  conv_lhs => rhs; lhs; rw [← l]
  rw [← (h).map_sup,comparison le_top e,inf_top_eq,
    sup_eq_right.mpr ((e.symm T).property.1.trans le_sup_left)]

def stack : Set.Icc K ⊤ ≃o N :=
  (stacked e y).iso le_top ((onto le_top y).comp (onto le_top e))

theorem stack_apply (x : L) : quotient le_top (stack e y) x = g (q x) :=
  (stacked e y).fixed le_top x

theorem decisions_stack : decisions (stack e y) = (m).clopens '' decisions e := by
  rw [decisions,decisions,← Set.range_comp]
  exact congrArg Set.range (funext fun x => Clopen.ext (stack_apply e y x.elt))

include r in
theorem stack_rare (t : IsRare T) : IsRare K := by
  intro x l
  apply top_le_iff.mpr
  apply ((h).reflects_top (upper_support e r) _).mp
  have v := (h).mono l
  rw [(h).map_top,(h).map_sup,at_base] at v
  exact top_unique (t _ v)

theorem stack_strict (t : IsRare T) (n : decisions e ≠ Set.univ) :
    decisions (stack e y) ⊂ decisions y := by
  rw [decisions_stack]
  refine ⟨Set.image_subset_range _ _,fun l => n (Set.eq_univ_of_forall fun x => ?_)⟩
  obtain ⟨u,k,o⟩ := l (Set.mem_range_self x)
  exact (m).clopens_injective (upper_support y t) o ▸ k

end IntervalWitness
end Order
end
