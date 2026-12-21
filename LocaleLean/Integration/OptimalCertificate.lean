/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CertificateCost
import LocaleLean.Integration.CoarsestPartition

/-! # Exact cost when a sufficient partition has decreasing masses

If a coarsest sufficient label is given in decreasing order of mass,
it minimizes every tail and hence the expected value. The argument
permits extra labels which subdivide a sufficient cell.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u

private theorem largest_prefix {r : ℕ → ℝ≥0∞} (anti : Antitone r)
    (s : Finset ℕ) {n : ℕ} (card : s.card ≤ n) :
    ∑ i ∈ s, r i ≤ ∑ i ∈ Finset.range n, r i := by
  let t := Finset.range n
  have cnt : (s \ t).card ≤ (t \ s).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (by simpa [t] using card)
  rw [← Finset.sum_inter_add_sum_sdiff s t, ← Finset.sum_inter_add_sum_sdiff t s,
    Finset.inter_comm s t]
  apply add_le_add le_rfl
  refine (Finset.sum_le_card_nsmul _ _ (r n) ?_).trans
    ((nsmul_le_nsmul_left bot_le cnt).trans (Finset.card_nsmul_le_sum _ _ _ ?_))
  · exact fun i hi => anti (le_of_not_gt fun lt => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_range.mpr lt))
  exact fun i hi => anti (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).le

variable {B : Type u} [SigmaFrame B] (ν : SigmaValuation B) {P : LowerSet B} {a : Set ℕ →σ B}

private theorem mass_sup_le (s : Finset ℕ) (f : ℕ → B) :
    ν (s.sup f) ≤ ∑ i ∈ s, ν (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (ν.map_sup _ _).trans (add_le_add le_rfl ih)

theorem Coarsest.prefix (coarse : Coarsest P a)
    (anti : Antitone fun i => ν (cells a i)) {W : ℕ → B} (h : ∀ i, W i ∈ P) (n : ℕ) :
    ν (partialSup W n) ≤ ν (partialSup (cells a) n) := by
  choose f le using fun i => coarse.2 (W i) (h i)
  let s := (Finset.range n).image f
  have incl : partialSup W n ≤ s.sup (cells a) := by
    dsimp only [s]
    rw [Finset.sup_image]
    exact Finset.sup_mono_fun fun i _ => le i
  have dis (i j : ℕ) (ne : i ≠ j) : Disjoint (cells a i) (cells a j) := by
    rw [disjoint_iff, cells, cells, ← a.map_inf, (Set.disjoint_singleton.mpr ne).eq_bot, a.map_bot]
  rw [ν.map_partialSup_eq_sum dis]
  exact (ν.mono incl).trans ((mass_sup_le ν _ _).trans
    (largest_prefix anti s (Finset.card_image_le.trans (Finset.card_range _).le)))

variable [IsFiniteValuation ν]

theorem Coarsest.remaining_eq (coarse : Coarsest P a)
    (anti : Antitone fun i => ν (cells a i)) (n : ℕ) :
    remaining ν P (n+1) = ν (a (Set.Ioi n)) := by
  have c := cell_tail a n
  refine le_antisymm (remaining_le ν P coarse.1 c.sup_eq_top) ?_
  refine le_iInf fun W => le_iInf fun good => le_iInf fun D => le_iInf fun cov => ?_
  apply ENNReal.le_of_add_le_add_left (ν.measure_ne_top (partialSup (cells a) (n+1)))
  rw [← ν.map_sup_of_Disjoint c.disjoint, c.sup_eq_top, ← cov]
  exact (ν.map_sup _ _).trans (add_le_add (coarse.prefix ν anti good _) le_rfl)

theorem Coarsest.optimal (coarse : Coarsest P a)
    (anti : Antitone fun i => ν (cells a i)) :
    profile ν P = Search.mean ν a ∧ bestMean ν P = Search.mean ν a := by
  have eq : profile ν P = Search.mean ν a := by
    rw [Search.mean_eq_sum_tails]
    exact tsum_congr (coarse.remaining_eq ν anti)
  exact ⟨eq, le_antisymm (iInf_le_of_le a (iInf_le _ coarse.1))
    (eq.ge.trans (profile_le_best ν P))⟩

theorem cell_disjoint (a : Set ℕ →σ B) (i j : ℕ) (ne : i ≠ j) :
    Disjoint (cells a i) (cells a j) := by
  rw [disjoint_iff, cells, cells, ← a.map_inf, (Set.disjoint_singleton.mpr ne).eq_bot, a.map_bot]

private theorem mass_vanishes {W : ℕ → B} (dis : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    Filter.Tendsto (fun i => ν (W i)) Filter.atTop (nhds 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (by rw [← ν.countably_additive dis]; exact ν.measure_ne_top _)

/-- In a finite measured algebra, successively choose an unused
cell of largest mass, defaulting to zero when exhausted. -/
private theorem largest_unused (a : Set ℕ →σ B) (D : B) :
    ∃ W, (W = ⊥ ∨ ∃ i, W = cells a i) ∧ Disjoint W D ∧
      ∀ i, Disjoint (cells a i) D → ν (cells a i) ≤ ν W := by
  classical
  let V (i) := if Disjoint (cells a i) D then cells a i else ⊥
  have sub (i) : V i ≤ cells a i := by unfold V; split <;> simp
  have max : ∃ k, ∀ i, ν (V i) ≤ ν (V k) := by
    by_cases h : ∃ j, 0 < ν (V j)
    · obtain ⟨j, pos⟩ := h
      obtain ⟨N, small⟩ := Filter.eventually_atTop.mp
        ((mass_vanishes ν (cell_disjoint a)).eventually_lt_const pos)
      obtain ⟨k, _, le⟩ := (Finset.range (N+j+1)).exists_max_image (fun i => ν (V i))
        ⟨j, Finset.mem_range.mpr (by omega)⟩
      refine ⟨k, fun i => ?_⟩
      by_cases lt : i < N
      · exact le i (Finset.mem_range.mpr (by omega))
      exact ((ν.mono (sub i)).trans (small i (le_of_not_gt lt)).le).trans
        (le j (Finset.mem_range.mpr (by omega)))
    push Not at h
    exact ⟨0, fun i => (h i).trans bot_le⟩
  obtain ⟨k, le⟩ := max
  refine ⟨V k, ?_, ?_, fun i dis => by simpa only [V, ite_eq_left dis] using le i⟩
  · unfold V
    split
    · exact .inr ⟨_, rfl⟩
    exact .inl rfl
  unfold V
  split
  · assumption
  exact disjoint_bot_left

variable {ν} (faith : Random.IsFaithful ν)

include faith in
/-- Discard empty cells and enumerate the others in decreasing order
of mass. If the list terminates it is continued by empty cells. -/
theorem Coarsest.arrange (coarse : Coarsest P a) :
    ∃ b, Coarsest P b ∧ Antitone (fun i => ν (cells b i)) := by
  choose pick source away max using largest_unused ν a
  let D : ℕ → B := Nat.rec ⊥ fun _ S => pick S ⊔ S
  let W (n : ℕ) := pick (D n)
  have eq (n : ℕ) : D n = partialSup W n := by
    induction n with
    | zero => rw [partialSup_zero]; rfl
    | succ n ih =>
      rw [partialSup_succ, ← ih]
  have dis (i j : ℕ) (ne : i ≠ j) : Disjoint (W i) (W j) := by
    have step (p q) (lt : p < q) : Disjoint (W q) (W p) :=
      (away (D q)).mono_right ((le_partialSup W lt).trans (eq q).ge)
    exact (lt_or_gt_of_ne ne).elim (fun lt => (step _ _ lt).symm) (step _ _)
  have mem (i) : W i ∈ P := by
    rcases source (D i) with e | ⟨j, e⟩
    · exact P.lower (e.le.trans bot_le) (coarse.1 0)
    exact P.lower e.le (coarse.1 j)
  have anti : Antitone (fun i => ν (W i)) := by
    intro i j le
    rcases source (D j) with z | ⟨k, e⟩
    · exact ν.mono (z.le.trans bot_le)
    have sub : D i ≤ D j := by rw [eq, eq]; exact partialSup_mono W le
    exact (ν.mono e.le).trans (max (D i) k ((away _).mono e.ge sub))
  have hit (i) : ∃ j, cells a i ≤ W j := by
    by_cases nz : cells a i = ⊥
    · exact ⟨0, nz.le.trans bot_le⟩
    have pos : 0 < ν (cells a i) := pos_iff_ne_zero.mpr fun e =>
      nz (faith _ _ bot_le (ν.map_bot.trans e.symm)).symm
    obtain ⟨n, lt⟩ := ((mass_vanishes ν dis).eventually_lt_const pos).exists
    by_contra! miss
    apply lt.not_ge
    apply max
    rw [eq]
    apply Finset.disjoint_sup_right.mpr
    intro j _
    change Disjoint _ (pick (D j))
    rcases source (D j) with e | ⟨k, e⟩
    · rw [e]
      exact disjoint_bot_right
    rw [e]
    exact cell_disjoint _ _ _ (fun eq => miss j ((congrArg (cells a) eq).le.trans e.ge))
  have cov : σSup W = ⊤ := top_unique
    ((ReportFamily.label_cover a).ge.trans (σSup_le _ _ fun i => by
      obtain ⟨j, le⟩ := hit i
      exact le.trans (le_σSup W j)))
  let b := Search.discrete W cov (fun _ _ => dis _ _)
  have cell : cells b = W := funext fun i => Search.result_singleton W i
  refine ⟨b, ⟨fun i => ?_, fun F good => ?_⟩, by rw [cell]; exact anti⟩
  · change cells b i ∈ P
    rw [cell]
    exact mem i
  obtain ⟨i, sub⟩ := coarse.2 _ good
  obtain ⟨j, le⟩ := hit i
  exact ⟨j, sub.trans (le.trans (congrFun cell j).ge)⟩

include faith in
theorem Glues.optimal (bool : ComplementedLattice B) (glue : Glues (P : Set B))
    (ok : Solves (P : Set B) Set.univ) :
    ∃ a, Coarsest P a ∧ Antitone (fun i => ν (cells a i)) ∧
      profile ν P = Search.mean ν a ∧ bestMean ν P = Search.mean ν a := by
  obtain ⟨_, c⟩ := (coarsest_iff faith bool P.lower).mpr ⟨ok, glue⟩
  obtain ⟨a, h, anti⟩ := Coarsest.arrange (P := P) faith c
  exact ⟨a, h, anti, h.optimal ν anti⟩

end
end LocaleLean.Integration.EventTask
