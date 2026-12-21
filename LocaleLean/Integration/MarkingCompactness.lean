/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.EscapingPartitions
import LocaleLean.Integration.MarkingPasting

/-! # Countable directed covers of markings

Over a common marking, containment in a countable directed union of
markings forces containment in a single member of that family.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
namespace Markings
variable {D E : Set (Clopen M)} {x y : Clopen M}
variable (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)
  (m : IsCoframeMap F)
open VanishingTests
variable (w : VanishingTests L)

/-- Membership can be checked on each piece of an earlier genuine partition. -/
structure LocalFamily (m : IsCoframeMap F) (H : Set (Clopen M)) : Prop where
  zero : ⊥ ∈ H
  restrict : ∀ {x}, x ∈ H → ∀ c : Clopen L, x ⊓ m.clopenHom c ∈ H
  join : ∀ {x y}, x ∈ H → y ∈ H → x ⊔ y ∈ H
  assemble : ∀ {f}, RegionsCover f ⊤ → Pairwise (fun i j => Disjoint (f i) (f j)) →
    ∀ x : Clopen M, (∀ i, x ⊓ m.clopenHom (f i) ∈ H) → x ∈ H

include b a s in
theorem local_of_marking (target : E ∈ Markings L M) (inc : Set.range m.clopens ⊆ E) :
    LocalFamily m E :=
  ⟨bot_mem target,fun h c => inf_mem target h (inc (Set.mem_range_self c)),
    sup_mem target,paste_mem b a s m target inc⟩

include b a s w in
theorem compact_local (q : IsCoframeMap F) (target : E ∈ Markings L M)
    (inc : Set.range q.clopens ⊆ E) (H : ℕ → Set (Clopen M)) (h : ∀ n, LocalFamily q (H n))
    (dir : Directed (· ⊆ ·) H) (cover : E ⊆ ⋃ n, H n) : ∃ n, E ⊆ H n := by
  let g := q.clopenHom
  let P (u : Clopen L) := ∃ n, ∀ x ∈ E, x ⊓ g u ∈ H n
  by_contra n
  have bad : ¬ P ⊤ := by
    rintro ⟨j,l⟩
    refine n ⟨j,fun x t => ?_⟩
    have o := l x t
    have v : x ⊓ g ⊤ = x := inf_eq_left.mpr (le_top.trans_eq (map_top g).symm)
    exact v ▸ o
  have step (u d : Clopen L) (p : P (u ⊓ d)) (r : P (u ⊓ dᶜ)) : P u := by
    obtain ⟨i,l⟩ := p
    obtain ⟨j,v⟩ := r
    obtain ⟨m,o,y⟩ := dir i j
    refine ⟨m,fun x t => ?_⟩
    have z := (h m).join (o (l _ t)) (y (v _ t))
    rwa [← inf_sup_left,← map_sup,← inf_sup_left,sup_compl_eq_top,inf_top_eq] at z
  obtain ⟨t,miss,d,c,p⟩ := path w P bad step
  let f := exits t
  have escape (j l : ℕ) : ∃ i ≥ l, ∃ x, x ∈ E ∧ x ⊓ g (f i) ∉ H j := by
    by_contra! z
    apply miss l
    refine ⟨j,fun x r => (h j).assemble c p _ (fun i => ?_)⟩
    change x ⊓ g (t l) ⊓ g (f i) ∈ H j
    rw [inf_assoc,← map_inf]
    rcases lt_or_ge i l with y|y
    · rw [show t l ⊓ f i = ⊥ from (before d y).eq_bot]
      rw [show x ⊓ g ⊥ = ⊥ from bot_unique (inf_le_right.trans (map_bot g).le)]
      exact (h j).zero
    rw [inf_eq_right.mpr (show f i ≤ t l from after d y)]
    exact z _ y _ r
  obtain ⟨i,u,x,j⟩ := diagonal (fun m l v => v ∈ E ∧ v ⊓ g (f l) ∉ H m) escape
  let z := x ∘ Function.invFun i
  obtain ⟨y,l,r⟩ := paste b a s q target inc c p z (fun a => (j _).1)
  obtain ⟨m,o⟩ := Set.mem_iUnion.mp (cover l)
  have l' : y ⊓ g (f (i m)) = x m ⊓ g (f (i m)) := by
    simpa only [z,Function.comp_apply,Function.leftInverse_invFun u.injective m] using r (i m)
  exact (j m).2 (l' ▸ (h m).restrict o (f (i m)))

include b a s w in
theorem compact (base : D ∈ Markings L M) (target : E ∈ Markings L M) (inc : D ⊆ E)
    (H : ℕ → Set (Clopen M)) (h : ∀ n, H n ∈ Markings L M) (k : ∀ n, D ⊆ H n)
    (dir : Directed (· ⊆ ·) H) (cover : E ⊆ ⋃ n, H n) : ∃ n, E ⊆ H n := by
  obtain ⟨A,-,e,rfl⟩ := base
  exact compact_local b a s w (coframe le_top e) target inc H
    (fun j => local_of_marking b a s _ (h j) (k j)) dir cover

end Markings
end Order
end
