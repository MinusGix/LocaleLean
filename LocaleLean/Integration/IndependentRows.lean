/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Order.Filter.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # A filter with continuum many independent generators

Use finite observations of subsets of the naturals. The generator
indexed by x forbids a finite observation consistent with x. Any
finite list of other generators admits an observation of x. Each
member of the full filter uses only finitely many generators.
-/

@[expose] public section

namespace LimitOpens.Independent
open Filter Cardinal
noncomputable section

abbrev Index := Set ℕ
abbrev Codes := Set Index

open Classical in
def test (x : Index) : Set ℕ := {n |
  let p := (Denumerable.eqv (Finset ℕ × Finset ℕ)).symm n
  p.1.filter (· ∈ x) ≠ p.2}

theorem avoid {U : Codes} (hu : U.Finite) {x : Index} (miss : x ∉ U) :
    ∃ n, n ∉ test x ∧ ∀ y ∈ U, n ∈ test y := by
  classical
  have pick (y : U) : ∃ n : ℕ, ¬ (n ∈ y.val ↔ n ∈ x) :=
    not_forall.mp fun h => miss (Set.ext h ▸ y.property)
  choose f bad using pick
  let := hu.fintype
  let d := Finset.univ.image f
  let e := Denumerable.eqv (Finset ℕ × Finset ℕ)
  refine ⟨e (d,d.filter (· ∈ x)),?_,?_⟩
  · simp only [test,Set.mem_ofPred_eq,e,Equiv.symm_apply_apply,ne_eq,not_not]
  intro y m
  simp only [test,Set.mem_ofPred_eq,e,Equiv.symm_apply_apply]
  intro eq
  let z : U := ⟨y,m⟩
  have k : f z ∈ d := Finset.mem_image_of_mem f (Finset.mem_univ z)
  have h : f z ∈ d.filter (· ∈ y) ↔ f z ∈ d.filter (· ∈ x) := eq ▸ Iff.rfl
  exact bad z (by simpa only [Finset.mem_filter,k,true_and] using h)

def system (K : Codes) : Filter ℕ where
  sets := {s | ∃ U ⊆ K, U.Finite ∧ ∀ n, (∀ y ∈ U, n ∈ test y) → n ∈ s}
  univ_sets := ⟨∅,Set.empty_subset _,Set.finite_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨U,k,c,h⟩ sub
    exact ⟨U,k,c,fun n m => sub (h n m)⟩
  inter_sets := by
    rintro _ _ ⟨U,k,c,h⟩ ⟨V,l,d,g⟩
    refine ⟨U ∪ V,Set.union_subset k l,c.union d,fun n m =>
      ⟨h n fun y t => m y (.inl t),g n fun y t => m y (.inr t)⟩⟩

theorem read (K : Codes) (x : Index) : test x ∈ system K ↔ x ∈ K := by
  constructor
  · rintro ⟨U,s,c,h⟩
    by_contra bad
    obtain ⟨n,k,l⟩ := avoid c (mt (@s x) bad)
    exact k (h n l)
  intro m
  exact ⟨{x},Set.singleton_subset_iff.mpr m,Set.finite_singleton _,fun n h =>
    h x (Set.mem_singleton _)⟩

theorem injective : Function.Injective system := by
  intro K J e
  ext x
  rw [← read,← read J,e]

theorem anti : Antitone system := by
  rintro K J s _ ⟨U,k,c,h⟩
  exact ⟨U,k.trans s,c,h⟩

theorem support {K : Codes} {s : Set ℕ} (m : s ∈ system K) :
    ∃ U : Codes, U.Finite ∧ ∀ J, U ⊆ J → s ∈ system J := by
  obtain ⟨U,_,c,h⟩ := m
  exact ⟨U,c,fun _ k => ⟨U,k,c,h⟩⟩

/-- The union of fewer than continuum many countable supports is small.
No regularity of the continuum is required. -/
theorem small_union {ι : Type} (U : ι → Codes) (c : ∀ i, (U i).Countable)
    (small : #ι < 𝔠) : #(↥(⋃ i, U i)) < 𝔠 := by
  refine (mk_iUnion_le U).trans_lt (mul_lt_of_lt aleph0_le_continuum small ?_)
  refine lt_of_le_of_lt (ciSup_le' fun i => ?_) aleph0_lt_continuum
  have := (c i).to_subtype
  exact mk_le_aleph0

theorem outside {K : Codes} (k : #K < 𝔠) :
    Nonempty (Index ↪ ↥(Kᶜ : Codes)) := by
  have hi : #Index ≤ #(↥(Kᶜ : Codes)) := by
    by_contra! small
    have lt := (mk_union_le Kᶜ K).trans_lt
      (add_lt_of_lt (aleph0_le_continuum.trans_eq mk_set_nat.symm)
        small (k.trans_eq mk_set_nat.symm))
    rw [Set.compl_union_self,Cardinal.mk_univ] at lt
    exact lt_irrefl _ lt
  exact (Cardinal.le_def _ _).mp hi

/-- Fixing fewer than continuum many coordinates still leaves a full power set of choices. -/
theorem vary {K : Codes} (k : #K < 𝔠) :
    ∃ f : Codes ↪ Codes, ∀ a, K ⊆ f a := by
  obtain ⟨e⟩ := outside k
  let f (a : Codes) := K ∪ (fun i => (e i).val) '' a
  have r (a : Codes) (x : Index) : (e x).val ∈ f a ↔ x ∈ a := by
    refine ⟨fun h => ?_,fun m => Or.inr (Set.mem_image_of_mem _ m)⟩
    obtain ⟨y,t,v⟩ := h.resolve_left (e x).property
    exact e.injective (Subtype.ext v) ▸ t
  have inj : Function.Injective f := by
    intro a b eq
    ext x
    rw [← r,← r b,eq]
  exact ⟨⟨f,inj⟩,fun _ => Set.subset_union_left⟩

end
end LimitOpens.Independent
