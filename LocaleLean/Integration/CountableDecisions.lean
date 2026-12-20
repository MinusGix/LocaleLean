/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing

/-! # A large family separated from countable unions

A real can record the answers to countably many membership questions
about a set of reals. For any countably many distinct competitors one
record of the answers rules them all out.
-/

namespace CountableDecisions
local notation "R" => Set ℕ

/-- Column zero gives the answers. Each subsequent column gives one question. -/
def record (x : ℕ → R) (a : R) : R :=
  {k | k.unpair.2 ∈ (if k.unpair.1 = 0 then a else x (k.unpair.1 - 1))}

theorem read {x y : ℕ → R} {a b : R} (e : record x a = record y b) :
    x = y ∧ a = b := by
  constructor
  · funext i
    ext k
    simpa [record] using
      Set.ext_iff.mp e (Nat.pair (i+1) k)
  ext k
  simpa [record] using Set.ext_iff.mp e (Nat.pair 0 k)

def answers (F : Set R) : Set R :=
  {s | ∃ x : ℕ → R, record x {i | x i ∈ F} = s}

theorem detects (F : Set R) {S : Set (Set R)} (c : S.Countable) :
    answers F ⊆ ⋃ G ∈ S, answers G ↔ F ∈ S := by
  refine ⟨fun h => ?_, fun k _ m => Set.mem_iUnion₂_of_mem k m⟩
  have u (x : ℕ → R) : ∃ G ∈ S, ∀ i, x i ∈ F ↔ x i ∈ G := by
    obtain ⟨G,t,y,e⟩ := Set.mem_iUnion₂.mp (h ⟨x,rfl⟩)
    obtain ⟨rfl,b⟩ := read e
    exact ⟨_,t,Set.ext_iff.mp b.symm⟩
  obtain ⟨G,t,_⟩ := u (fun _ => ∅)
  obtain ⟨g,rfl⟩ := c.exists_eq_range ⟨G,t⟩
  by_contra n
  have diff (i) : ∃ a, ¬ (a ∈ F ↔ a ∈ g i) :=
    not_forall.mp (fun w => n ⟨i,(Set.ext w).symm⟩)
  choose x d using diff
  obtain ⟨_,⟨i,rfl⟩,p⟩ := u x
  exact d i (p i)

end CountableDecisions
