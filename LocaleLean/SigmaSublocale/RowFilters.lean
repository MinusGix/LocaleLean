/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.LimitBasis

/-! # Many filters containing the cofinite filter without a countable basis

Use disjoint rows, each divided into even and odd places. At even
places impose eventual membership on every row. At odd places use
an arbitrary second filter to choose the rows. The even places give
a diagonal obstruction and the odd places record the second filter.
-/

namespace LimitOpens
open Filter

def spread (F : Filter ℕ) : Filter ℕ where
  sets := {S | (∀ i : ℕ, ∀ᶠ j in atTop, Nat.pair i (2*j) ∈ S) ∧
    ∀ᶠ i in F, ∀ᶠ j in atTop, Nat.pair i (2*j+1) ∈ S}
  univ_sets := ⟨fun _ => Eventually.of_forall fun _ => trivial,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial⟩
  sets_of_superset h sub := ⟨fun i => (h.1 i).mono fun _ h => sub h,
    h.2.mono fun _ t => t.mono fun _ e => sub e⟩
  inter_sets h k := ⟨fun i => (h.1 i).and (k.1 i),
    (h.2.and k.2).mono fun _ u => u.1.and u.2⟩

theorem spread_free (F : Filter ℕ) : spread F ≤ cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro n
  refine ⟨fun i => ?_,Eventually.of_forall fun i => ?_⟩
  · filter_upwards [eventually_gt_atTop n] with j gt
    exact ne_of_gt ((show n < 2*j by omega).trans_le (Nat.right_le_pair _ _))
  filter_upwards [eventually_gt_atTop n] with j gt
  exact ne_of_gt ((show n < 2*j+1 by omega).trans_le (Nat.right_le_pair _ _))

theorem spread_neBot (F : Filter ℕ) : (spread F).NeBot :=
  ⟨fun e => by
    have h : (∅ : Set ℕ) ∈ spread F := by rw [e]; simp
    exact (h.1 0).exists.elim fun _ he => he⟩

theorem spread_large (F : Filter ℕ) : ¬ (spread F).IsCountablyGenerated := by
  intro count
  obtain ⟨U,b⟩ := (spread F).exists_antitone_basis
  have mem (i) : U i ∈ spread F := b.toHasBasis.mem_of_mem trivial
  choose f inc using fun i => ((mem i).1 i).exists
  let S := {n : ℕ | n.unpair.2 ≠ 2 * f n.unpair.1}
  have h : S ∈ spread F := by
    refine ⟨fun i => ?_,Eventually.of_forall fun i => Eventually.of_forall fun j => ?_⟩
    · filter_upwards [eventually_gt_atTop (f i)] with j gt
      simp only [S,Set.mem_ofPred_eq,Nat.unpair_pair]
      omega
    simp only [S,Set.mem_ofPred_eq,Nat.unpair_pair]
    omega
  obtain ⟨i,_,sub⟩ := b.toHasBasis.mem_iff.mp h
  have bad := sub (inc i)
  simp [S] at bad

def encoded (A : Set ℕ) : Set ℕ :=
  {n | n.unpair.2 % 2 = 0 ∨ n.unpair.1 ∈ A}

theorem mem_spread_iff (F : Filter ℕ) (A : Set ℕ) : encoded A ∈ spread F ↔ A ∈ F := by
  constructor
  · intro h
    apply eventually_mem_set.mp
    filter_upwards [h.2] with i hi
    obtain ⟨j,hj⟩ := hi.exists
    simp only [encoded,Set.mem_ofPred_eq,Nat.unpair_pair] at hj
    exact hj.resolve_left (by omega)
  intro mem
  refine ⟨fun i => Eventually.of_forall fun j => ?_,?_⟩
  · simp [encoded]
  filter_upwards [mem] with i hi
  exact Eventually.of_forall fun j => by simp [encoded,hi]

theorem spread_injective : Function.Injective spread := by
  intro F G eq
  ext A
  rw [← mem_spread_iff,← mem_spread_iff G,eq]

end LimitOpens
