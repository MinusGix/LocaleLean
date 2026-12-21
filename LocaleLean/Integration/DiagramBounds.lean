/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DirectedDiagram

/-! # Computing countable joins and finite meets at a common stage

The universal bounds can be checked against a representative at a
single further stage. This lets us put the σ-frame operations on
the order without transporting along chosen representatives.
-/

open Order SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
namespace DirectedDiagram
variable (D : DirectedDiagram X) {i j k : ι}


theorem low (i : ι) : IsBot (D.inc i ⊥) := by
  intro z
  obtain ⟨j,y,rfl⟩ := D.one z
  obtain ⟨k,h,l⟩ := D.common i j
  rw [D.compare_at _ _ h l,(D.step h).map_bot]
  exact bot_le

theorem high (i : ι) : IsTop (D.inc i ⊤) := by
  intro z
  obtain ⟨j,y,rfl⟩ := D.one z
  obtain ⟨k,h,l⟩ := D.common i j
  rw [D.compare_at _ _ l h,(D.step h).map_top]
  exact le_top

theorem glb (x y : X i) : IsGLB {D.inc i x,D.inc i y} (D.inc i (x ⊓ y)) := by
  constructor
  · rintro z (rfl|e)
    · exact (D.inc_le _ _).mpr inf_le_left
    rw [Set.mem_singleton_iff.mp e]
    exact (D.inc_le _ _).mpr inf_le_right
  intro z k
  obtain ⟨j,w,rfl⟩ := D.one z
  obtain ⟨_,l,h⟩ := D.common j i
  rw [D.compare_at _ _ l h,(D.step h).map_inf]
  exact le_inf ((D.compare_at _ _ l h).mp (k (Set.mem_insert _ _)))
    ((D.compare_at _ _ l h).mp (k (Set.mem_insert_of_mem _ rfl)))

theorem lub (x y : X i) : IsLUB {D.inc i x,D.inc i y} (D.inc i (x ⊔ y)) := by
  constructor
  · rintro z (rfl|e)
    · exact (D.inc_le _ _).mpr le_sup_left
    rw [Set.mem_singleton_iff.mp e]
    exact (D.inc_le _ _).mpr le_sup_right
  intro z k
  obtain ⟨j,w,rfl⟩ := D.one z
  obtain ⟨_,h,l⟩ := D.common i j
  rw [D.compare_at _ _ h l,(D.step h).map_sup]
  exact sup_le ((D.compare_at _ _ h l).mp (k (Set.mem_insert _ _)))
    ((D.compare_at _ _ h l).mp (k (Set.mem_insert_of_mem _ rfl)))

theorem sequence_lub (s : ℕ → X i) :
    IsLUB (Set.range fun n => D.inc i (s n)) (D.inc i (σSup s)) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (D.inc_le _ _).mpr (le_σSup _ _)
  intro z k
  obtain ⟨j,w,rfl⟩ := D.one z
  obtain ⟨_,h,l⟩ := D.common i j
  rw [D.compare_at _ _ h l,(D.step h).map_σSup]
  exact σSup_le _ _ fun n => (D.compare_at _ _ h l).mp (k (Set.mem_range_self n))

theorem bounds (a b : D.Limit) :
    (∃ c, IsGLB {a,b} c) ∧ ∃ d, IsLUB {a,b} d := by
  obtain ⟨i,x,y,rfl,rfl⟩ := D.pair a b
  exact ⟨⟨_,D.glb x y⟩,_,D.lub x y⟩

theorem seq_bound (s : ℕ → D.Limit) : ∃ c, IsLUB (Set.range s) c := by
  obtain ⟨i,t,h⟩ := D.sequence s
  rw [← funext h]
  exact ⟨_,D.sequence_lub t⟩

instance : SigmaCompleteLattice D.Limit where
  top := D.inc D.start.some ⊤
  bot := D.inc D.start.some ⊥
  le_top := D.high _
  bot_le := D.low _
  inf a b := (D.bounds a b).1.choose
  sup a b := (D.bounds a b).2.choose
  inf_le_left a b := (D.bounds a b).1.choose_spec.1 (Set.mem_insert _ _)
  inf_le_right a b := (D.bounds a b).1.choose_spec.1 (Set.mem_insert_of_mem _ rfl)
  le_inf x a b h l := (D.bounds a b).1.choose_spec.2 (by
    rintro _ (rfl|e)
    · exact h
    rwa [Set.mem_singleton_iff.mp e])
  le_sup_left a b := (D.bounds a b).2.choose_spec.1 (Set.mem_insert _ _)
  le_sup_right a b := (D.bounds a b).2.choose_spec.1 (Set.mem_insert_of_mem _ rfl)
  sup_le a b x h l := (D.bounds a b).2.choose_spec.2 (by
    rintro _ (rfl|e)
    · exact h
    rwa [Set.mem_singleton_iff.mp e])
  σSup s := (D.seq_bound s).choose
  le_σSup s i := (D.seq_bound s).choose_spec.1 (Set.mem_range_self i)
  σSup_le s _ l := (D.seq_bound s).choose_spec.2 (by rintro _ ⟨i,rfl⟩; exact l i)

end DirectedDiagram
end SigmaFrame
end
