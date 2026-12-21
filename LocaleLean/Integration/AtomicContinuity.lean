/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicPresentation

/-! # Stability, finite prices and covers in an atomic presentation

Positive weights on noncomplemented atoms are exactly the obstruction
to stable σ-continuity. A σ-finite law can still be infinite on an
atom. It suffices that some countable generating set for the top
consists of finite-price atoms.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
namespace AtomicPresentation
variable {ι L : Type*} [Order.Coframe L] (p : AtomicPresentation ι L)
variable {s t : Set ι} {A B : L}

theorem necessary (i) (h : DetectsJoins (p.pt i)) (c : s.Countable)
    (l : p.pt i ≤ p.hull s) : i ∈ s := by
  rcases s.eq_empty_or_nonempty with z|ne
  · rw [z] at l
    exact ((p.atom i).ne_bot (bot_unique (by simpa [hull] using l))).elim
  obtain ⟨u,rfl⟩ := c.exists_eq_range ne
  rw [p.hull_range] at l
  obtain ⟨n,b⟩ := h _ l
  exact ⟨n,(p.pt_le.mp b).symm⟩

theorem detect_iff (i) : DetectsJoins (p.pt i) ↔ IsComplemented (p.pt i) := by
  refine ⟨fun h => ?_,fun c f => (atom_sigma (p.atom i) c f).mp⟩
  obtain ⟨s,c,e⟩ := p.generates ⊤
  have miss : ¬ p.pt i ≤ p.hull (s \ {i}) :=
    fun l => (p.necessary i h (c.mono Set.sdiff_subset) l).2 rfl
  refine ⟨p.hull (s \ {i}),IsCompl.of_eq (((p.atom i).le_iff.mp inf_le_left).resolve_right
    fun k => miss (k.ge.trans inf_le_right)) (top_unique (e.ge.trans (p.hull_le.mpr ?_)))⟩
  intro j m
  by_cases k : j = i
  · exact (p.pt_le.mpr k).trans le_sup_left
  exact (show p.pt j ≤ p.hull (s \ {i}) from p.subset ⟨m,k⟩).trans le_sup_right

theorem countable_complemented : {i | IsComplemented (p.pt i)}.Countable := by
  obtain ⟨s,c,e⟩ := p.generates ⊤
  exact c.mono fun i h => p.necessary i ((p.detect_iff i).mpr h) c (le_top.trans e.ge)

theorem admissible_of_complemented {w : ι → ℝ≥0∞}
    (h : ∀ i, w i ≠ 0 → IsComplemented (p.pt i)) : p.Admissible w := by
  intro s c _ i l miss
  exact Classical.byContradiction fun bad =>
    miss (p.necessary i ((p.detect_iff i).mpr (h i bad)) c l)

variable (ρ : SigmaValuation L)

theorem stable_iff : ρ.StablySigmaContinuous ↔
    ∀ i, ρ (p.pt i) ≠ 0 → IsComplemented (p.pt i) := by
  refine ⟨fun h i m => (p.detect_iff i).mp (h.detects (p.atom i) m),?_⟩
  classical
  intro h A f m
  rw [p.formula ρ]
  conv_rhs => arg 1; ext n; rw [p.formula ρ]
  rw [← cost_iUnion _ (u := fun n => p.points (A ⊓ f n))
    (fun _ _ l => p.points_mono (inf_le_inf_left _ (m l)))]
  apply tsum_congr
  intro i
  by_cases z : ρ (p.pt i) = 0
  · simp [Set.indicator_apply,z]
  have e : i ∈ p.points (A ⊓ σSup f) ↔ i ∈ ⋃ n, p.points (A ⊓ f n) := by
    simp only [points,Set.mem_ofPred_eq,le_inf_iff,Set.mem_iUnion,
      atom_sigma (p.atom i) (h i z),exists_and_left]
  simp only [Set.indicator_apply,e]

theorem sigmaFinite_iff : ρ.IsSigmaFiniteValuation ↔
    ∃ s : Set ι, s.Countable ∧ p.hull s = ⊤ ∧ ∀ i ∈ s, ρ (p.pt i) ≠ ∞ := by
  constructor
  · intro h
    obtain ⟨u,_,e,fin⟩ := h.exists_cover
    obtain ⟨s,c,l,k⟩ := p.generators u
    refine ⟨s,c,k.trans e,fun i m => ?_⟩
    obtain ⟨n,b⟩ := Set.mem_iUnion.mp (l m)
    exact ne_top_of_le_ne_top (fin n) (ρ.mono b)
  rintro ⟨s,c,e,fin⟩
  rcases s.eq_empty_or_nonempty with z|ne
  · rw [z] at e
    have k : (⊥ : L) = ⊤ := by simpa [hull] using e
    exact ⟨fun _ => ⊥,monotone_const,(σSup_const _).trans k,fun _ => by simp⟩
  obtain ⟨u,rfl⟩ := c.exists_eq_range ne
  rw [p.hull_range,σSup_eq_σSup_partialSup] at e
  refine ⟨_,partialSup_mono _,e,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨fin _ (Set.mem_range_self n),ih⟩) (ρ.map_sup _ _)

theorem zero_iff (A : L) : ρ A = 0 ↔ ∀ i ∈ p.points A, ρ (p.pt i) = 0 := by
  refine ⟨fun e _ l => bot_unique ((ρ.mono l).trans e.le),fun h => ?_⟩
  rw [p.formula ρ,cost,tsum_eq_zero_iff]
  intro i
  by_cases m : i ∈ p.points A
  · rw [Set.indicator_of_mem m]; exact h i m
  rw [Set.indicator_of_notMem m]

include p in
theorem finite_zeros_iff : (∃ ν : SigmaValuation L, ν.IsFiniteValuation ∧
    ∀ A, ν A = 0 ↔ ρ A = 0) ↔ ρ.StablySigmaContinuous := by
  classical
  rw [p.stable_iff]
  constructor
  · rintro ⟨ν,_,e⟩ i h
    exact (p.stable_iff ν).mp ν.stablySigmaContinuous_of_finite i (mt (e _).mp h)
  intro h
  let s := {i | ρ (p.pt i) ≠ 0}
  have : Countable s := (p.countable_complemented.mono
    (show s ⊆ {j | IsComplemented (p.pt j)} from fun i => h i)).to_subtype
  obtain ⟨n,inj⟩ := Countable.exists_injective_nat s
  let w (i : ι) := if m : i ∈ s then (2⁻¹ : ℝ≥0∞) ^ n ⟨i,m⟩ else 0
  have z (i) : w i = 0 ↔ ρ (p.pt i) = 0 := by
    by_cases m : i ∈ s
    · simp [w,m,show ρ (p.pt i) ≠ 0 from m]
    simp [w,m,not_not.mp (show ¬ ρ (p.pt i) ≠ 0 from m)]
  have a := p.admissible_of_complemented (w := w) fun i b => h i (mt (z i).mpr b)
  refine ⟨a.law,⟨?_⟩,fun A => ?_⟩
  · have eq : s.indicator w = w := by
      ext i
      by_cases m : i ∈ s
      · rw [Set.indicator_of_mem m]
      rw [Set.indicator_of_notMem m]; simp [w,m]
    rw [a.apply,cost]
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
    calc
      _ ≤ ∑' i, w i := tsum_le_tsum (Set.indicator_le_self' (fun _ _ => zero_le))
      _ = ∑' i : s, w i := by rw [tsum_subtype,eq]
      _ = ∑' i : s, (2⁻¹ : ℝ≥0∞) ^ n i := tsum_congr fun i => by simp [w,i.property]
      _ ≤ _ := (tsum_comp_le_tsum_of_injective inj
        (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i)).trans_eq ENNReal.tsum_geometric_two
  rw [p.zero_iff,p.zero_iff ρ]
  simp_rw [a.at_pt,z]

private theorem match_finitely {D : Set L} (m : DirectedOn (· ≥ ·) D) {C : L} (c : C ∈ D)
    (s : Finset ι) : ∃ A ∈ D, A ≤ C ∧ ∀ i ∈ s, p.pt i ≤ A → p.pt i ≤ sInf D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C,c,le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,a,l,h⟩ := ih
    have t : ∃ B ∈ D, p.pt i ≤ B → p.pt i ≤ sInf D := by
      by_cases b : p.pt i ≤ sInf D
      · exact ⟨C,c,fun _ => b⟩
      by_contra! bad
      exact b (le_sInf fun X k => (bad X k).1)
    obtain ⟨B,b,k⟩ := t
    obtain ⟨V,v,x,y⟩ := m A a B b
    refine ⟨V,v,x.trans l,fun j e z => ?_⟩
    rcases Finset.mem_insert.mp e with rfl|r
    · exact k (z.trans y)
    exact h j r (z.trans x)

include p in
theorem cocontinuous : ρ.IsCocontinuousOnFinite := by
  classical
  rintro D m _ ⟨C,c,fin⟩
  refine le_antisymm (le_iInf fun A => le_iInf fun a => ρ.mono (sInf_le a)) ?_
  let w := ρ ∘ p.pt
  let f := (p.points C).indicator w
  have z : ∑' i, f i ≠ ∞ := fun e => fin.ne ((p.formula ρ C).trans e)
  have t := (ENNReal.tendsto_tsum_compl_atTop_zero z).const_add (ρ (sInf D))
  rw [add_zero] at t
  apply ge_of_tendsto t
  refine Filter.Eventually.of_forall fun s => ?_
  obtain ⟨A,a,l,h⟩ := p.match_finitely m c s
  refine iInf₂_le_of_le A a ?_
  rw [p.formula ρ A,p.formula ρ (sInf D),cost,cost]
  erw [tsum_subtype {i | i ∉ s} f,← tsum_add]
  apply tsum_le_tsum
  intro i
  by_cases u : i ∈ p.points A
  swap
  · rw [Set.indicator_of_notMem u]; exact zero_le
  rw [Set.indicator_of_mem u]
  by_cases b : i ∈ s
  · exact le_add_right ((Set.indicator_of_mem (show i ∈ p.points (sInf D) from h i b u) w).ge)
  have k : i ∈ p.points C := p.points_mono l u
  exact le_add_left ((Set.indicator_of_mem (show i ∈ {x | x ∉ s} from b) f).trans
    (Set.indicator_of_mem k w)).ge

end AtomicPresentation
end SigmaValuation
end
