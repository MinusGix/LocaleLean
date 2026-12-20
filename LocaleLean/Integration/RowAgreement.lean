/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitCoin

/-! # What agreement with one law entails at a limit row

All ordinary rows can be tested independently of the limit. A price
on the limit row can be read only when some permitted accompaniment
on the other rows has finite cost. Countably many basic observations
detect all such prices when the limit has a countable basis.
-/

open scoped ENNReal
open Filter SigmaValuation SigmaCompleteLattice
noncomputable section
namespace LimitOpens
variable {X : Type*} [SigmaFrame X] {F G : Filter ℕ}
variable {μ ν : SigmaValuation (LimitOpens ⊥ X)} {x y : X}

/-- An observation confined to the limit in the separated presentation. -/
def tipOnly (x : X) : LimitOpens ⊥ X := ⟨(x,⊥),fun _ _ h => h _ le_rfl (by simp)⟩

def separated {F : Filter ℕ} (a : LimitOpens F X) : LimitOpens ⊥ X :=
  loosen bot_le a

def Agree (F : Filter ℕ) (μ ν : SigmaValuation (LimitOpens ⊥ X)) :=
  ∀ a : LimitOpens F X, μ (separated a) = ν (separated a)

/-- Finite cost of some accompanying rows for the indicated limit test. -/
def Visible (F : Filter ℕ) (μ : SigmaValuation (LimitOpens ⊥ X)) (x : X) :=
  ∃ S ∈ F, μ (below ⊥ (mask S x)) ≠ ∞

theorem separated_price (μ : SigmaValuation (LimitOpens ⊥ X)) (a : LimitOpens F X) :
    μ (separated a) = μ (tipOnly (tip a)) + μ (below ⊥ (rows a)) := by
  have e : separated a = tipOnly (tip a) ⊔ below ⊥ (rows a) :=
    ext (sup_bot_eq _).symm (bot_sup_eq _).symm
  have d : Disjoint (tipOnly (tip a)) (below ⊥ (rows a)) :=
    disjoint_iff.mpr (ext (inf_bot_eq _) (bot_inf_eq _))
  exact (congrArg μ e).trans (μ.map_sup_of_Disjoint d)

theorem Agree.row_price (e : Agree F μ ν) (r : RowOpens X) :
    μ (below ⊥ r) = ν (below ⊥ r) := e (below F r)

theorem Agree.visible (e : Agree F μ ν) (v : Visible F μ x) :
    μ (tipOnly x) = ν (tipOnly x) := by
  obtain ⟨S,h,f⟩ := v
  have a := e (tail h x)
  rw [separated_price,separated_price,← e.row_price] at a
  exact (ENNReal.add_left_inj f).mp a

theorem visible_bot (F : Filter ℕ) (μ : SigmaValuation (LimitOpens ⊥ X)) :
    Visible F μ ⊥ := by
  have h : mask Set.univ (⊥ : X) = ⊥ := by
    funext i
    simp only [mask,ite_self]
    rfl
  refine ⟨Set.univ,univ_mem,?_⟩
  rw [h,show below ⊥ (⊥ : RowOpens X) = ⊥ from rfl,μ.map_bot]
  exact ENNReal.zero_ne_top

theorem Visible.sup (u : Visible F μ x) (v : Visible F μ y) : Visible F μ (x ⊔ y) := by
  obtain ⟨S,s,f⟩ := u
  obtain ⟨T,t,g⟩ := v
  have l : below ⊥ (mask (S ∩ T) (x ⊔ y)) ≤ below ⊥ (mask S x) ⊔ below ⊥ (mask T y) := by
    refine ⟨bot_le,mask_le.mpr fun n m => ?_⟩
    exact sup_le_sup (mask_le.mp (le_refl (mask S x)) n m.1)
      (mask_le.mp (le_refl (mask T y)) n m.2)
  exact ⟨_,inter_mem s t,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f,g⟩)
    ((μ.mono l).trans (μ.map_sup _ _))⟩

theorem tip_limit (μ : SigmaValuation (LimitOpens ⊥ X)) (u : ℕ → X) (m : Monotone u) :
    μ (tipOnly (σSup u)) = ⨆ i, μ (tipOnly (u i)) := by
  have eq : tipOnly (σSup u) = σSup (fun i => tipOnly (u i)) :=
    ext rfl (σSup_const (⊥ : RowOpens X)).symm
  rw [eq,μ.σcontinuous (fun _ _ h => ⟨m h,le_refl _⟩)]

/-- The finite masks on a countable basis determine the entire
agreement class, including the infinite prices. -/
theorem Agree.transfer {b : ℕ → X}
    (basis : ∀ a u : X, (∀ i, b i ≤ a → b i ≤ u) → a ≤ u)
    (d : ∀ i, Visible F μ (b i) → Visible G μ (b i)) (e : Agree G μ ν) :
    Agree F μ ν := by
  classical
  intro a
  rw [separated_price,separated_price,← e.row_price]
  by_cases f : μ (below ⊥ (rows a)) = ∞
  · rw [f,add_top,add_top]
  let u (i : ℕ) := if b i ≤ tip a ∧ ∀ᶠ n in F, b i ≤ rows a n then b i else ⊥
  have v (i : ℕ) : Visible G μ (u i) := by
    unfold u
    split
    next h =>
      refine d i ⟨_,h.2,ne_top_of_le_ne_top f (μ.mono ⟨le_rfl,mask_le.mpr ?_⟩)⟩
      exact fun _ m => m
    exact visible_bot _ _
  have j (i : ℕ) : Visible G μ (partialSup u i) := by
    induction i with
    | zero => rw [partialSup_zero]; exact visible_bot _ _
    | succ n ih => rw [partialSup_succ]; exact (v n).sup ih
  have t : tip a = σSup u := by
    refine le_antisymm (a.test _ fun c l m => basis _ _ fun i h => ?_)
      (σSup_le _ _ fun i => ?_)
    · exact (show b i ≤ u i from (ite_eq_left
        (show b i ≤ tip a ∧ ∀ᶠ n in F, b i ≤ rows a n from
          ⟨h.trans l,m.mono fun _ k => h.trans k⟩)).ge).trans (le_σSup u i)
    unfold u
    split
    next h => exact h.1
    exact bot_le
  rw [t,σSup_eq_σSup_partialSup,tip_limit _ _ (partialSup_mono _),
    tip_limit _ _ (partialSup_mono _)]
  exact congrArg (· + μ (below ⊥ (rows a))) (iSup_congr fun i => e.visible (j i))

end LimitOpens
end
