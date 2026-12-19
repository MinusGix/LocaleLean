/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IdealQuestions

/-! # Countable atomic models of observation

A countable space with positive mass at every point has the full
powerset as event algebra. A T₁ topology with a clopen basis gives a
representable observer. Splitting it by any event preserves this.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Atomic
open SigmaValuation SigmaCompleteLattice Conditioning
noncomputable section
universe u
variable {α : Type u}

open MeasureTheory in
/-- Full-support probability with prescribed positive weights along an
enumeration. In the injective case the weights are singleton masses. -/
theorem weighted [Countable α] (f : ℕ → α) (onto : Function.Surjective f) (w : ℕ → ℝ≥0∞)
    (positive : ∀ i, 0 < w i) (total : ∑' i, w i = 1) :
    ∃ ν : SigmaValuation (Set α), IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧
      (Function.Injective f → ∀ i, ν {f i} = w i) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have meas (V : Set α) : MeasurableSet V := trivial
  let m (n : ℕ) := w n • Measure.dirac (f n)
  let ρ := Measure.sum m
  let ν : SigmaValuation (Set α) := {
    toFun := fun U => ρ U
    map_bot' := measure_empty
    monotone' := fun _ _ le => measure_mono le
    modular' := fun U V => (measure_union_add_inter U (meas V)).symm
    σcontinuous' := fun _ mono => mono.measure_iUnion }
  have one : ν ⊤ = 1 := by
    change ρ Set.univ = 1
    rw [Measure.sum_apply_of_countable]
    simpa [m, smul_apply] using total
  let _ : IsProbabilityValuation ν := ⟨one⟩
  refine ⟨ν, inferInstance, fun U V le eq => le_antisymm le ?_, ?_⟩
  · intro x hx
    by_contra miss
    obtain ⟨i, rfl⟩ := onto x
    have zero : ρ (V \ U) = 0 := by
      rw [measure_sdiff le (meas U).nullMeasurableSet (ν.measure_ne_top U),
        show ρ U = ρ V from eq, tsub_self]
    have pos : 0 < ρ (V \ U) := by
      rw [Measure.sum_apply_of_countable]
      refine lt_of_lt_of_le ?_ (le_tsum _ i)
      unfold m
      rw [smul_apply, Measure.dirac_apply_of_mem
        (show f i ∈ V \ U from ⟨hx, miss⟩), smul_eq_mul, mul_one]
      exact positive i
    exact pos.ne' zero
  · intro inj i
    change ρ {f i} = _
    rw [Measure.sum_apply_of_countable, tsum_eq_single i]
    · simp [m, smul_apply]
    intro j ne
    simp [m, smul_apply, inj.eq_iff, ne]

/-- A countable nonempty set admits a faithful probability on all events. -/
theorem probability (α : Type u) [Countable α] [Nonempty α] :
    ∃ ν : SigmaValuation (Set α), IsProbabilityValuation ν ∧ Random.IsFaithful ν := by
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  let w (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have pos (i) : 0 < w i :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  have total : ∑' n, w n = 1 := by
    simp_rw [w, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel] <;> norm_num
  obtain ⟨ν, p, h, _⟩ := weighted f onto w pos total
  exact ⟨ν, p, h⟩

/-- A direct description of zero-dimensional T₁ test families. -/
structure ClopenBasis (S : Set (Set α)) : Prop where
  full : Set.univ ∈ S
  inter {U V} : U ∈ S → V ∈ S → U ∩ V ∈ S
  local_mem {U} : (∀ x ∈ U, ∃ V ∈ S, x ∈ V ∧ V ⊆ U) → U ∈ S
  singleton (x : α) : {x}ᶜ ∈ S
  basis {U} (u : U ∈ S) {x} : x ∈ U → ∃ V ∈ S, Vᶜ ∈ S ∧ x ∈ V ∧ V ⊆ U

namespace ClopenBasis
variable {S : Set (Set α)}

def observer (s : ClopenBasis S) : ObservationInterior (Set α) where
  box A := {x | ∃ U ∈ S, x ∈ U ∧ U ⊆ A}
  le _ _ := by rintro ⟨_, _, mem, le⟩; exact le mem
  idem _ := by
    ext x
    exact ⟨fun ⟨_, _, hx, le⟩ => le hx, fun ⟨U, u, hx, le⟩ =>
      ⟨U, u, hx, fun _ hy => ⟨U, u, hy, le⟩⟩⟩
  top := Set.eq_univ_iff_forall.mpr fun x => ⟨_, s.full, Set.mem_univ x, Set.Subset.rfl⟩
  inf A B := by
    ext x
    constructor
    · rintro ⟨U, u, hx, le⟩
      exact ⟨⟨U, u, hx, fun _ hy => (le hy).1⟩, ⟨U, u, hx, fun _ hy => (le hy).2⟩⟩
    rintro ⟨⟨U, u, hx, a⟩, ⟨V, v, hy, b⟩⟩
    exact ⟨_, s.inter u v, ⟨hx, hy⟩, Set.inter_subset_inter a b⟩

theorem fixed (s : ClopenBasis S) (U : Set α) : s.observer.box U = U ↔ U ∈ S := by
  constructor
  · intro e
    exact s.local_mem fun x hx => (show x ∈ s.observer.box U from e.symm ▸ hx)
  exact fun u => le_antisymm (s.observer.le _) (fun _ hx => ⟨U, u, hx, Set.Subset.rfl⟩)

theorem arises (s : ClopenBasis S) {ν : SigmaValuation (Set α)} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) : s.observer.Arises ν := by
  apply (s.observer.arises_iff faith (by infer_instance)).mpr
  constructor
  · intro A ne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ne
    exact ⟨_, _, (s.fixed _).mpr (s.singleton x), isCompl_compl.symm,
      Set.singleton_ne_empty x, Set.singleton_subset_iff.mpr hx⟩
  intro A B a _ bad
  obtain ⟨x, hx, miss⟩ := Set.not_subset.mp bad
  obtain ⟨V, v, c, mem, le⟩ := s.basis ((s.fixed _).mp a) hx
  exact ⟨_, _, (s.fixed _).mpr c, (s.fixed _).mpr v,
    top_unique ((sup_compl_eq_top (x := V)).ge.trans (sup_le_sup_right le _)),
    fun sub => miss (sub mem), (inf_compl_eq_bot (a := V)).le.trans bot_le⟩

theorem empty (s : ClopenBasis S) : ∅ ∈ S :=
  s.local_mem fun _ h => (Set.notMem_empty _ h).elim

theorem union (s : ClopenBasis S) {U V} (u : U ∈ S) (v : V ∈ S) : U ∪ V ∈ S := by
  apply s.local_mem
  rintro x (hx | hx)
  · exact ⟨U, u, hx, Set.subset_union_left⟩
  exact ⟨V, v, hx, Set.subset_union_right⟩

theorem zeroDimensional [Countable α] [Nonempty α] (s : ClopenBasis S) :
    IsZeroDimensionalσFrame s.observer.Reports := by
  constructor
  intro U
  have select (x : α) : ∃ V : Set α, V ∈ S ∧ Vᶜ ∈ S ∧ V ⊆ U.val ∧ (x ∈ U.val → x ∈ V) := by
    by_cases h : x ∈ U.val
    · obtain ⟨V, v, c, hx, le⟩ := s.basis ((s.fixed _).mp U.property) h
      exact ⟨V, v, c, le, fun _ => hx⟩
    exact ⟨∅, s.empty, by simpa using s.full, Set.empty_subset _, fun hx => (h hx).elim⟩
  choose V v c sub inc using select
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  let a (i) : s.observer.Reports := ⟨V (f i), (s.fixed _).mpr (v _)⟩
  refine ⟨a, fun i => ⟨⟨⟨_, (s.fixed _).mpr (c (f i))⟩, Subtype.ext inf_compl_eq_bot,
    Subtype.ext sup_compl_eq_top⟩, sub _⟩, le_antisymm ?_ (σSup_le a _ fun i => sub _)⟩
  intro x hx
  obtain ⟨i, rfl⟩ := onto x
  exact (le_σSup a i : (a i).val ⊆ (σSup a).val) (inc _ hx)

theorem hasBasis {ι : Type*} [Countable ι] [Nonempty ι] (s : ClopenBasis S) (B : ι → Set α)
    (mem : ∀ i, B i ∈ S) (refine : ∀ U ∈ S, ∀ x ∈ U, ∃ i, x ∈ B i ∧ B i ⊆ U) :
    Certification.HasBasis s.observer.Reports := by
  obtain ⟨f, onto⟩ := exists_surjective_nat ι
  refine ⟨fun n => ⟨_, (s.fixed _).mpr (mem (f n))⟩, fun U V bad => ?_⟩
  obtain ⟨x, hx, miss⟩ := Set.not_subset.mp (show ¬ U.val ⊆ V.val from bad)
  obtain ⟨i, hi, le⟩ := refine U.val ((s.fixed _).mp U.property) x hx
  obtain ⟨n, rfl⟩ := onto i
  exact ⟨n, le, fun h => miss (h hi)⟩

end ClopenBasis

/-- Add the decision of D. Locally each answer of the bit leaves just
the old topology on its side. -/
def splitBy (S : Set (Set α)) (D : Set α) : Set (Set α) :=
  {U | ∀ x ∈ U, ∃ V ∈ S, x ∈ V ∧ ∀ y ∈ V, (y ∈ D ↔ x ∈ D) → y ∈ U}

variable {S : Set (Set α)} {D : Set α}

theorem splitBy.old (D : Set α) : S ⊆ splitBy S D :=
  fun U u _ hx => ⟨U, u, hx, fun _ hy _ => hy⟩

theorem splitBy.yes (s : ClopenBasis S) (D : Set α) : D ∈ splitBy S D :=
  fun _ hx => ⟨_, s.full, trivial, fun _ _ eq => eq.mpr hx⟩

theorem splitBy.no (s : ClopenBasis S) (D : Set α) : Dᶜ ∈ splitBy S D :=
  fun _ hx => ⟨_, s.full, trivial, fun _ _ eq h => hx (eq.mp h)⟩

theorem ClopenBasis.split (s : ClopenBasis S) (D : Set α) : ClopenBasis (splitBy S D) := by
  refine ⟨splitBy.old D s.full, ?_, ?_, fun x => splitBy.old D (s.singleton x), ?_⟩
  · intro U V u v x hx
    obtain ⟨A, a, ha, ua⟩ := u x hx.1
    obtain ⟨B, b, hb, vb⟩ := v x hx.2
    exact ⟨_, s.inter a b, ⟨ha, hb⟩, fun y hy eq => ⟨ua y hy.1 eq, vb y hy.2 eq⟩⟩
  · intro U h x hx
    obtain ⟨V, v, mem, le⟩ := h x hx
    obtain ⟨B, b, hb, ok⟩ := v x mem
    exact ⟨B, b, hb, fun y hy eq => le (ok y hy eq)⟩
  intro U u x hx
  obtain ⟨B, b, hb, ok⟩ := u x hx
  obtain ⟨A, a, c, ha, sub⟩ := s.basis b hb
  let V := {y | y ∈ A ∧ (y ∈ D ↔ x ∈ D)}
  refine ⟨V, ?_, ?_, ⟨ha, Iff.rfl⟩, fun y hy => ok y (sub hy.1) hy.2⟩
  · exact fun y hy => ⟨A, a, hy.1, fun z hz eq => ⟨hz, eq.trans hy.2⟩⟩
  intro y hy
  by_cases h : y ∈ A
  · exact ⟨_, s.full, trivial, fun z _ eq hz => hy ⟨h, eq.symm.trans hz.2⟩⟩
  exact ⟨_, c, h, fun z hz _ hv => hz hv.1⟩

/-- Any finer topology deciding D contains the displayed tests. -/
theorem splitBy.least {T : Set (Set α)} (t : ClopenBasis T) (old : S ⊆ T)
    (yes : D ∈ T) (no : Dᶜ ∈ T) : splitBy S D ⊆ T := by
  intro U u
  apply t.local_mem
  intro x hx
  obtain ⟨V, v, mem, le⟩ := u x hx
  by_cases h : x ∈ D
  · exact ⟨_, t.inter (old v) yes, ⟨mem, h⟩,
      fun y hy => le y hy.1 (iff_of_true hy.2 h)⟩
  exact ⟨_, t.inter (old v) no, ⟨mem, h⟩,
    fun y hy => le y hy.1 (iff_of_false hy.2 h)⟩

/-- A countable cover by good reports in a fixed powerset. -/
def Covers (S : Set (Set α)) (P : Set α → Prop) : Prop :=
  ∃ W : ℕ → Set α, σSup W = ⊤ ∧ ∀ i, W i ∈ S ∧ P (W i)

theorem covers_iff [Nonempty α] [Countable α] {P : Set α → Prop} :
    Covers S P ↔ ∀ x, ∃ U ∈ S, x ∈ U ∧ P U := by
  constructor
  · rintro ⟨W, cov, ok⟩ x
    obtain ⟨i, mem⟩ := (Set.iUnion_eq_univ_iff.mp (show ⋃ i, W i = Set.univ from cov)) x
    exact ⟨W i, (ok i).1, mem, (ok i).2⟩
  intro h
  choose U u mem ok using h
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  refine ⟨fun i => U (f i), ?_, fun i => ⟨u _, ok _⟩⟩
  change ⋃ i, U (f i) = Set.univ
  apply Set.iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨i, rfl⟩ := onto x
  exact ⟨i, mem _⟩

end
end LocaleLean.Integration.Atomic
