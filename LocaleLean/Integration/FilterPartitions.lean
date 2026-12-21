/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FilterMarks

/-! # The exact failure of partition soundness for filter logics

A countable partition with all Boolean subjoins can fail to be a
genuine cover precisely when the neighbourhood filter at the extra
point has a free ultrafilter as a countable image.
-/

open TopologicalSpace SigmaSublocale SigmaValuation SigmaCompleteLattice
open LocaleLean.Integration Order
open scoped ENNReal
noncomputable section
namespace SpatialRegions
variable {α : Type*} [TopologicalSpace α]
local notation "X" => Opens α
local notation "L" => SigmaSublocale (Opens α)
local notation "C" => Clopen (SigmaSublocale (Opens α))
namespace FilterOpens
open FiniteLaw
variable {F : Filter α} [F.NeBot] {A B : SigmaSublocale (Opens α)}

/-- The image filter on the natural numbers contains all co-singletons
and decides every subset. -/
def FreeImage (F : Filter α) : Prop :=
  ∃ f : α → ℕ, (∀ i, (f ⁻¹' {i})ᶜ ∈ F) ∧
    ∀ S : Set ℕ, f ⁻¹' S ∈ F ∨ (f ⁻¹' S)ᶜ ∈ F

variable (h : Presents F) {w : ℕ → Clopen (SigmaSublocale (Opens α))}
  {a : Clopen (SigmaSublocale (Opens α))}

theorem value_compl {A B : L} (k : IsCompl A B) :
    limit h ≤ B ↔ ¬ limit h ≤ A := by
  refine ⟨fun b u => limit_zero h (bot_unique (k.disjoint u b)),fun m => ?_⟩
  exact ((atom_or (limit_atom h)).mp (le_top.trans k.sup_eq_top.ge)).resolve_left m

theorem partition_disjoint (p : PartitionSum w a) {i j : ℕ} (n : i ≠ j) :
    Disjoint (points (w i)) (points (w j)) := by
  apply Set.disjoint_left.mpr
  intro x l r
  have t : (w i).elt ⊓ (w j).elt = ⊥ := congrArg Clopen.elt (p.pair n).eq_bot
  exact (minimal x).ne_bot (bot_unique ((le_inf l r).trans t.le))

theorem unsound_of_free (k : FreeImage F) (h : Presents F) : ¬ PartitionSound L := by
  obtain ⟨f,m,d⟩ := k
  choose w t e using fun i => (clopen_small h _).mpr (m i)
  have r (S : Set ℕ) : ∃ c : C, points c = f ⁻¹' S := by
    rcases d S with g|g
    · obtain ⟨c,_,v⟩ := (clopen_large h _).mpr g
      exact ⟨c,v⟩
    obtain ⟨c,_,v⟩ := (clopen_small h _).mpr g
    exact ⟨c,v⟩
  have p : PartitionSum w ⊤ := by
    refine ⟨fun i j n => ?_,⟨fun _ _ => le_top,fun b u => ?_⟩,fun S => ?_⟩
    · apply le_compl_iff_disjoint_right.mp
      apply compare.mp
      rw [points_compl,e,e]
      exact fun x a b => n ((show f x = i from a).symm.trans b)
    · apply compare.mp
      intro x _
      exact compare.mpr (u (Set.mem_range_self (f x))) (by rw [e]; exact Set.mem_singleton _)
    obtain ⟨c,k⟩ := r S
    refine ⟨c,?_,?_⟩
    · rintro _ ⟨i,u,rfl⟩
      exact compare.mp (by rw [e,k]; exact Set.preimage_mono (Set.singleton_subset_iff.mpr u))
    intro b u
    apply compare.mp
    rw [k]
    intro x a
    exact compare.mpr (u ⟨f x,a,rfl⟩) (by rw [e]; exact Set.mem_singleton _)
  intro s
  exact limit_zero h (bot_unique (((s p) _).mpr
    (fun i => (value_compl h (w i).isCompl').mpr (t i))))

variable [T1Space α]

/-- Each original point must already be covered, since it is itself
complemented. -/
theorem hits (k : IsLUB (Set.range w) a) {x : α} (m : x ∈ points a) :
    ∃ i, x ∈ points (w i) := by
  by_contra! n
  let c : C := ⟨_,_,(atom_compl x).symm⟩
  have g : a ≤ c := by
    apply k.2
    rintro _ ⟨i,rfl⟩
    exact (atom_compl x).le_right_iff.mpr
      (((minimal x).not_le_iff_disjoint.mp (n i)).symm)
  exact (minimal x).ne_bot (bot_unique ((atom_compl x).disjoint le_rfl (le_trans m g)))

variable [Countable α]

theorem gap_at_limit (p : PartitionSum w a) (k : ¬ RegionsCover w a) :
    limit h ≤ a.elt ∧ ∀ i, ¬ limit h ≤ (w i).elt := by
  have n := mt (Band.gap_empty p.lub).mp k
  have m (i) : Band.gap a w ≤ (w i).compl := inf_le_right.trans (_root_.iInf_le _ i)
  have t : limit h ≤ Band.gap a w := by
    by_contra l
    apply n
    apply bot_unique
    refine (order h).mpr ⟨fun x r => ?_,fun g => (l g).elim⟩
    have j : atom x ≤ Band.gap a w := r
    obtain ⟨i,z⟩ := hits p.lub (j.trans inf_le_left)
    exact ((side (w i).isCompl').mp (j.trans (m i)) z).elim
  exact ⟨t.trans inf_le_left,fun i => (value_compl h (w i).isCompl').mp (t.trans (m i))⟩

include h in
theorem free_of_unsound (n : ¬ PartitionSound L) : FreeImage F := by
  unfold PartitionSound at n
  push Not at n
  obtain ⟨w,a,p,k⟩ := n
  obtain ⟨u,t⟩ := gap_at_limit h p k
  have m := (clopen_large h _).mp ⟨a,u,rfl⟩
  have get (x : α) : ∃ i, x ∈ points a → x ∈ points (w i) := by
    by_cases b : x ∈ points a
    · obtain ⟨i,r⟩ := hits p.lub b
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun j => (b j).elim⟩
  choose f r using get
  refine ⟨f,fun i => ?_,fun S => ?_⟩
  · have l := (clopen_small h _).mp ⟨w i,t i,rfl⟩
    apply Filter.mem_of_superset (Filter.inter_mem m l)
    rintro x ⟨b,c⟩ (e : f x = i)
    exact c (e ▸ r x b)
  obtain ⟨v,l,g⟩ := p.separate S
  by_cases j : limit h ≤ v.elt
  · left
    have b := (clopen_large h _).mp ⟨v,j,rfl⟩
    apply Filter.mem_of_superset (Filter.inter_mem m b)
    rintro x ⟨y,z⟩
    by_contra o
    have q := compare.mpr (g (f x) o) (r x y)
    rw [points_compl] at q
    exact q z
  right
  have b := (clopen_small h _).mp ⟨v,j,rfl⟩
  apply Filter.mem_of_superset (Filter.inter_mem m b)
  rintro x ⟨y,z⟩ o
  exact z (compare.mpr (l (f x) o) (r x y))

include h in
theorem sound_iff : PartitionSound L ↔ ¬ FreeImage F :=
  ⟨fun t k => unsound_of_free k h t,fun n => by_contra fun k => n (free_of_unsound h k)⟩

end FilterOpens
end SpatialRegions
end
