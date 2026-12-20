/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointJoins

/-! # Countably generated regions and their atomic weights

A region may contain atoms absent from every member of a countable
generating family. A σ-valuation counts the weights of *all* its atoms.
It also counts just the weights of any countable generating set, once
per atom. Thus any extra points have weight zero if the sum is finite.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation

/-- A listing without duplicates of atoms in a coframe, in which every
element is a countable join of listed atoms. The list itself may have
arbitrary cardinality. -/
structure AtomicPresentation (ι L : Type*) [Order.Coframe L] where
  pt : ι → L
  inj : Function.Injective pt
  atom : ∀ i, IsAtom (pt i)
  generates : ∀ A, ∃ s : Set ι, s.Countable ∧ (⨆ i ∈ s, pt i) = A

namespace AtomicPresentation
variable {ι L : Type*} [Order.Coframe L] (p : AtomicPresentation ι L)
variable {s t : Set ι} {A B : L}

def hull (s : Set ι) : L := ⨆ i ∈ s, p.pt i

def points (A : L) : Set ι := {i | p.pt i ≤ A}

theorem hull_le : p.hull s ≤ A ↔ s ⊆ p.points A := by
  simp only [hull,iSup_le_iff]
  exact ⟨fun h i m => h i m,fun h _ m => h m⟩

theorem subset : s ⊆ p.points (p.hull s) := p.hull_le.mp le_rfl

theorem points_mono (h : A ≤ B) : p.points A ⊆ p.points B := fun _ l =>
  (show p.pt _ ≤ A from l).trans h

theorem hull_points (A : L) : p.hull (p.points A) = A := by
  obtain ⟨s,_,e⟩ := p.generates A
  refine le_antisymm (p.hull_le.mpr (Set.Subset.refl _)) (e.ge.trans ?_)
  exact p.hull_le.mpr (Set.Subset.trans (p.hull_le.mp e.le) p.subset)

theorem pt_le {i j : ι} : p.pt i ≤ p.pt j ↔ i = j :=
  ⟨fun l => p.inj (((p.atom j).le_iff.mp l).resolve_left (p.atom i).ne_bot),
    fun e => (congrArg p.pt e).le⟩

theorem points_pt (i : ι) : p.points (p.pt i) = {i} := Set.ext fun _ => p.pt_le

theorem points_sup (A B : L) : p.points (A ⊔ B) = p.points A ∪ p.points B :=
  Set.ext fun i => atom_or (p.atom i)

theorem points_inf (A B : L) : p.points (A ⊓ B) = p.points A ∩ p.points B :=
  Set.ext fun _ => le_inf_iff

theorem points_bot : p.points ⊥ = ∅ :=
  Set.eq_empty_of_forall_notMem fun i h => (p.atom i).ne_bot (bot_unique h)

theorem points_finite (s : Finset ι) : p.points (s.sup p.pt) = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.points_bot]
  | @insert i s _ ih => simp [p.points_sup,p.points_pt,ih]

variable (ρ : SigmaValuation L)

theorem finite_sum (s : Finset ι) : ρ (s.sup p.pt) = ∑ i ∈ s, ρ (p.pt i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s miss ih =>
    have h : ¬ p.pt i ≤ s.sup p.pt := by
      change i ∉ p.points _
      rwa [p.points_finite]
    have eq := ((p.atom i).le_iff.mp (show p.pt i ⊓ s.sup p.pt ≤ p.pt i from inf_le_left))
      |>.resolve_right (fun e => h (e.ge.trans inf_le_right))
    rw [Finset.sup_insert,ρ.map_sup_of_disjoint eq,ih,Finset.sum_insert miss]

/-- Total weight of a set, with each element counted exactly once. -/
def cost (w : ι → ℝ≥0∞) (s : Set ι) := ∑' i, s.indicator w i

theorem cost_mono (w : ι → ℝ≥0∞) (h : s ⊆ t) : cost w s ≤ cost w t :=
  tsum_le_tsum (Set.indicator_le_indicator_of_subset h (fun _ => zero_le))

theorem cost_le (h : s ⊆ p.points A) : cost (ρ ∘ p.pt) s ≤ ρ A := by
  classical
  rw [cost,tsum_eq_iSup_sum]
  apply iSup_le
  intro u
  simp only [Set.indicator_apply,← Finset.sum_filter,Function.comp_apply,← p.finite_sum]
  exact ρ.mono (Finset.sup_le fun _ m => h (Finset.mem_filter.mp m).2)

theorem cost_finset (w : ι → ℝ≥0∞) (s : Finset ι) : cost w s = ∑ i ∈ s, w i := by
  rw [cost,tsum_eq_sum (s := s) (fun i hi => Set.indicator_of_notMem hi _)]
  exact Finset.sum_congr rfl fun i m => Set.indicator_of_mem m _

theorem hull_range (u : ℕ → ι) : p.hull (Set.range u) = σSup (p.pt ∘ u) := by
  refine le_antisymm (p.hull_le.mpr ?_) (σSup_le _ _ fun n => p.subset (Set.mem_range_self n))
  rintro _ ⟨i,rfl⟩
  exact le_σSup (p.pt ∘ u) i

theorem countable_sum (h : s.Countable) : ρ (p.hull s) = cost (ρ ∘ p.pt) s := by
  classical
  refine le_antisymm ?_ (p.cost_le ρ p.subset)
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e,hull]
  obtain ⟨u,rfl⟩ := h.exists_eq_range ne
  rw [p.hull_range,σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono _)]
  apply iSup_le
  intro n
  let t := (Finset.range n).image u
  have l : (t : Set ι) ⊆ Set.range u := fun _ m =>
    (Finset.mem_image.mp m).elim fun i hi => ⟨i,hi.2⟩
  refine le_trans ?_ (cost_mono (ρ ∘ p.pt) l)
  rw [cost_finset,show ρ ∘ p.pt = fun i => ρ (p.pt i) from rfl,← p.finite_sum]
  exact ρ.mono (Finset.sup_le fun i m => Finset.le_sup (Finset.mem_image_of_mem u m))

theorem formula (A : L) : ρ A = cost (ρ ∘ p.pt) (p.points A) := by
  obtain ⟨s,c,e⟩ := p.generates A
  rw [← e]
  exact le_antisymm ((p.countable_sum ρ c).le.trans (cost_mono _ p.subset))
    (p.cost_le ρ (Set.Subset.refl _))

/-- A finite-cost countable set can acquire only zero-weight points
upon taking its join. -/
def Admissible (w : ι → ℝ≥0∞) := ∀ s : Set ι, s.Countable → cost w s ≠ ∞ →
  ∀ i ∈ p.points (p.hull s), i ∉ s → w i = 0

theorem admissible : p.Admissible (ρ ∘ p.pt) := by
  intro s c f i l miss
  by_contra bad
  have k := Set.indicator_le_indicator_of_subset (p.subset (s := s))
    (show 0 ≤ ρ ∘ p.pt from fun _ => zero_le)
  have e := (p.countable_sum ρ c).symm.trans (p.formula ρ _)
  apply (lt_irrefl (cost (ρ ∘ p.pt) s))
  apply lt_of_lt_of_eq _ e.symm
  refine ENNReal.tsum_lt_tsum (i := i) f k ?_
  rwa [Set.indicator_of_notMem miss,Set.indicator_of_mem l,pos_iff_ne_zero]

variable {p} {w : ι → ℝ≥0∞}

theorem Admissible.cost_hull (h : p.Admissible w) (c : s.Countable) :
    cost w (p.points (p.hull s)) = cost w s := by
  by_cases f : cost w s = ∞
  · exact le_antisymm (by rw [f]; exact le_top) (cost_mono _ p.subset)
  apply tsum_congr
  intro i
  by_cases l : i ∈ p.points (p.hull s)
  · rw [Set.indicator_of_mem l]
    by_cases m : i ∈ s
    · rw [Set.indicator_of_mem m]
    rw [Set.indicator_of_notMem m,h s c f i l m]
  rw [Set.indicator_of_notMem l,Set.indicator_of_notMem (show i ∉ s from fun m => l (p.subset m))]

theorem cost_iUnion (w : ι → ℝ≥0∞) {u : ℕ → Set ι} (m : Monotone u) :
    cost w (⋃ i, u i) = ⨆ i, cost w (u i) := by
  let g i n := (u n).indicator w i
  have inc (i) : Monotone (g i) := fun _ _ l =>
    Set.indicator_le_indicator_of_subset (m l) (show 0 ≤ w from fun _ => zero_le) i
  have eq (i) : (⋃ n, u n).indicator w i = ⨆ n, g i n := by
    by_cases h : i ∈ ⋃ n, u n
    · rw [Set.indicator_of_mem h]
      obtain ⟨n,k⟩ := Set.mem_iUnion.mp h
      refine le_antisymm (le_iSup_of_le n (Set.indicator_of_mem k w).ge) ?_
      exact iSup_le fun n => Set.indicator_le_self' (fun _ _ => zero_le) _
    rw [Set.indicator_of_notMem h]
    have hn (n) : i ∉ u n := fun k => h (Set.mem_iUnion.mpr ⟨n,k⟩)
    simp [g,hn]
  simp_rw [cost,eq,tsum_eq_iSup_sum,ENNReal.finsetSum_iSup_of_monotone inc]
  exact iSup_comm

theorem generators (p : AtomicPresentation ι L) (f : ℕ → L) :
    ∃ s : Set ι, s.Countable ∧ s ⊆ ⋃ n, p.points (f n) ∧ p.hull s = σSup f := by
  choose t c e using fun n => p.generates (f n)
  refine ⟨⋃ n, t n,Set.countable_iUnion c,
    Set.iUnion_mono fun n => p.hull_le.mp (e n).le,le_antisymm (p.hull_le.mpr ?_) ?_⟩
  · exact Set.iUnion_subset fun n => p.hull_le.mp ((e n).le.trans (le_σSup _ n))
  exact σSup_le _ _ fun n =>
    (e n).ge.trans (p.hull_le.mpr ((Set.subset_iUnion t n).trans p.subset))

theorem Admissible.continuous (h : p.Admissible w) {f : ℕ → L} (m : Monotone f) :
    cost w (p.points (σSup f)) = ⨆ i, cost w (p.points (f i)) := by
  obtain ⟨s,c,l,e⟩ := p.generators f
  refine le_antisymm ?_ (iSup_le fun i => cost_mono _ (p.points_mono (le_σSup f i)))
  rw [← e,h.cost_hull c,← cost_iUnion w (u := fun i => p.points (f i))
    (fun _ _ k => p.points_mono (m k))]
  exact cost_mono _ l

def Admissible.law (h : p.Admissible w) : SigmaValuation L where
  toFun A := cost w (p.points A)
  map_bot' := by simp [p.points_bot,cost]
  monotone' _ _ l := cost_mono _ (p.points_mono l)
  modular' A B := by
    classical
    rw [p.points_sup,p.points_inf,cost,cost,cost,cost,← tsum_add,← tsum_add]
    exact tsum_congr fun i => by
      by_cases a : i ∈ p.points A <;> by_cases b : i ∈ p.points B <;>
        simp [a,b]
  σcontinuous' _ m := h.continuous m

theorem Admissible.apply (h : p.Admissible w) (A : L) :
    h.law A = cost w (p.points A) := rfl

theorem Admissible.at_pt (h : p.Admissible w) (i) : h.law (p.pt i) = w i := by
  rw [h.apply,p.points_pt]
  classical
  simp [cost,Set.indicator_apply]

/-- The classification includes infinite and non-σ-finite laws. -/
def laws (p : AtomicPresentation ι L) : SigmaValuation L ≃ {w // p.Admissible w} where
  toFun ρ := ⟨ρ ∘ p.pt,p.admissible ρ⟩
  invFun w := w.property.law
  left_inv ρ := SigmaValuation.ext fun A => (p.formula ρ A).symm
  right_inv w := Subtype.ext (funext w.property.at_pt)

end AtomicPresentation
end SigmaValuation
end
