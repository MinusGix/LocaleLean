/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.LimitOpens

/-! # The observable basis detects the character of the filter -/

namespace LimitOpens
open Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] {F : Filter ℕ}

open Classical in
/-- The same test on each selected row, and bottom everywhere else. -/
def mask (S : Set ℕ) (x : X) : RowOpens X := fun i => if i ∈ S then x else ⊥

theorem mask_le {S : Set ℕ} {x : X} {r : RowOpens X} :
    mask S x ≤ r ↔ ∀ n ∈ S, x ≤ r n := by
  refine ⟨fun h n hn => by simpa [mask,hn] using h n,fun h n => ?_⟩
  by_cases hn : n ∈ S
  · simpa [mask,hn] using h n hn
  simp [mask,hn]

/-- Test x at the tip and on the rows S. -/
def tail {S : Set ℕ} (h : S ∈ F) (x : X) : LimitOpens F X :=
  ⟨(x,mask S x),fun _ _ k => k _ le_rfl
    ((eventually_mem_set.mpr h).mono fun _ hn => (mask_le.mp le_rfl) _ hn)⟩

theorem tail_le {S : Set ℕ} (h : S ∈ F) {x : X} {a : LimitOpens F X} :
    tail h x ≤ a ↔ x ≤ tip a ∧ ∀ n ∈ S, x ≤ rows a n :=
  and_congr_right' mask_le

/-- A pattern with full tip recovers membership in F. -/
theorem read [Nontrivial X] (F : Filter ℕ) (S : Set ℕ) :
    (∃ a : LimitOpens F X, tip a = ⊤ ∧ rows a = mask S ⊤) ↔ S ∈ F := by
  refine ⟨?_,fun h => ⟨tail h ⊤,rfl,rfl⟩⟩
  rintro ⟨a,t,r⟩
  by_contra bad
  apply top_ne_bot (α := X)
  rw [← t]
  exact bot_unique (a.test ⊥ fun c _ e => by
    by_contra miss
    apply bad
    apply eventually_mem_set.mp
    filter_upwards [e] with n le
    by_contra hn
    rw [r] at le
    exact miss (by simpa [mask,hn] using le))

/-- Every basis member seeing the limit row has a filter-large
support among the ordinary rows. -/
theorem support_mem (a : LimitOpens F X) (nz : tip a ≠ ⊥) :
    {n | rows a n ≠ ⊥} ∈ F := by
  by_contra bad
  apply nz
  apply bot_unique
  apply a.test
  intro c _ e
  by_contra miss
  apply bad
  exact e.mono fun n le he => miss (le.trans he.le)

theorem filter_of_basis [Nontrivial X] (h : SigmaFrame.HasCountableBasis (LimitOpens F X)) :
    F.IsCountablyGenerated := by
  obtain ⟨a,b⟩ := h
  let T := fun i => {n | rows (a i) n ≠ ⊥}
  suffices F.HasBasis (fun i => tip (a i) ≠ ⊥) T from this.isCountablyGenerated
  apply hasBasis_iff.mpr
  intro S
  constructor
  · intro hS
    by_contra! bad
    have le : tail hS (⊤ : X) ≤ above F ⊥ := by
      apply b
      intro i hi
      apply (le_above _).mpr
      by_contra miss
      apply bad i (fun e => miss e.le)
      intro n hn
      by_contra no
      have l : rows (a i) n ≤ mask S ⊤ n := hi.2 n
      exact hn (bot_unique (by simpa [mask,no] using l))
    exact top_ne_bot (α := X) (bot_unique le.1)
  rintro ⟨i,hi,sub⟩
  exact mem_of_superset (support_mem (a i) hi) sub

theorem basis (b : SigmaFrame.HasCountableBasis X) (h : F.IsCountablyGenerated) :
    SigmaFrame.HasCountableBasis (LimitOpens F X) := by
  obtain ⟨B,hB⟩ := RowOpens.basis b
  obtain ⟨c,hc⟩ := b
  obtain ⟨s,hs⟩ := F.exists_antitone_basis
  let u : ℕ ⊕ (ℕ × ℕ) → LimitOpens F X := Sum.elim (fun i => below F (B i))
    fun ij => tail (hs.toHasBasis.mem_of_mem (i := ij.1) trivial) (c ij.2)
  obtain ⟨g,onto⟩ := exists_surjective_nat (ℕ ⊕ (ℕ × ℕ))
  refine ⟨u ∘ g,fun a b le => ?_⟩
  have covers (i) : u i ≤ a → u i ≤ b := by
    obtain ⟨n,rfl⟩ := onto i
    exact le n
  refine ⟨a.test (tip b) ?_,hB _ _ (fun i hi => (covers (.inl i)
    ((below_le F).mpr hi)).2)⟩
  intro x l e
  obtain ⟨i,_,sub⟩ := hs.toHasBasis.mem_iff.mp e
  exact hc _ _ fun j hj => (covers (.inr (i,j))
    ((tail_le (hs.toHasBasis.mem_of_mem (i := i) trivial)).mpr
      ⟨hj.trans l,fun _ hn => hj.trans (sub hn)⟩)).1

theorem basis_iff [Nontrivial X] (b : SigmaFrame.HasCountableBasis X) (F : Filter ℕ) :
    SigmaFrame.HasCountableBasis (LimitOpens F X) ↔ F.IsCountablyGenerated :=
  ⟨filter_of_basis,basis b⟩

end
end LimitOpens
