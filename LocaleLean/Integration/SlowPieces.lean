/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IdealPromotion
import LocaleLean.Integration.SolutionOrder

/-! # Arbitrarily slow certification on every relative open part of one good event

If there is an event with no nonempty relatively open common answer,
every prescribed rate can be forced simultaneously on all the
nonempty relatively open parts of a *good* event. This stronger
conclusion needs a second diagonalization. The row indices used to
decode a rate do not depend on the requested rate.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw Filter
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
    {b : X →σ B} {ν : SigmaValuation B} [IsFiniteValuation ν]
    {D : B} {v : ℕ → ℕ → B}

namespace Slow

/-- An open imposing the first n stage bounds. -/
def initial (U : ℕ → ℕ → X) (g : ℕ → ℕ) (n : ℕ) : X :=
  (Finset.range n).inf fun k => U k (g k)

theorem prefix_le (U : ℕ → ℕ → X) (g : ℕ → ℕ) {j n : ℕ} (lt : j < n) :
    initial U g n ≤ U j (g j) := Finset.inf_le (Finset.mem_range.mpr lt)

theorem le_prefix {U : ℕ → ℕ → X} {g : ℕ → ℕ} {E : B} {n : ℕ}
    (le : ∀ k < n, E ≤ b (U k (g k))) : E ≤ b (initial U g n) := by
  induction n with
  | zero => simp [initial, b.map_top]
  | succ n ih =>
    rw [initial, Finset.range_add_one, Finset.inf_insert, b.map_inf]
    exact le_inf (le _ (Nat.lt_succ_self _)) (ih fun k h => le k (Nat.lt_succ_of_lt h))

/-- Each round may activate one new infinite list of lower bounds,
depending on all earlier choices. Keep all lists already activated. -/
theorem diagonal (U : ℕ → ℕ → X) (base : ℕ → ℕ) (rates : ℕ → ℕ → ℕ)
    (pick : ℕ → X → ℕ) :
    ∃ g : ℕ → ℕ, base ≤ g ∧ ∀ i k, i ≤ k → rates (pick i (initial U g i)) k ≤ g k := by
  let active (i : ℕ) (s : X × Finset ℕ) := insert (pick i s.1) s.2
  let bound (i : ℕ) (s : X × Finset ℕ) :=
    max (base i) ((active i s).sup fun t => rates t i)
  let state : ℕ → X × Finset ℕ := Nat.rec (⊤, ∅)
    fun i s => (U i (bound i s) ⊓ s.1, active i s)
  let g i := bound i (state i)
  have eq (i) : initial U g i = (state i).1 := by
    induction i with
    | zero => simp [initial, state]
    | succ i ih =>
      rw [initial, Finset.range_add_one, Finset.inf_insert]
      exact congrArg (U i (g i) ⊓ ·) ih
  refine ⟨g, fun _ => le_max_left _ _, fun i k h => ?_⟩
  rw [eq]
  have mem : pick i (state i).1 ∈ active k (state k) := by
    induction k, h using Nat.le_induction with
    | base => exact Finset.mem_insert_self _ _
    | succ k _ ih => exact Finset.mem_insert_of_mem ih
  exact (Finset.le_sup (f := fun t => rates t k) mem).trans (le_max_right _ _)

theorem masks (mono : ∀ k, Monotone (v k))
    (rows : ∀ k, D ∈ saturate b (oneMember (v k))) :
    ∃ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) ∧ (∀ k, D ≤ b (σSup (U k))) ∧
      ∀ k n, ∃ r, b (U k n) ⊓ D ≤ v k r := by
  choose W cov good using rows
  refine ⟨fun k => partialSup (W k), fun _ => partialSup_mono _, fun k => ?_, ?_⟩
  · rw [← σSup_eq_σSup_partialSup]; exact cov k
  intro k n
  dsimp only
  induction n with
  | zero => exact ⟨0, by rw [partialSup_zero, b.map_bot, bot_inf_eq]; exact bot_le⟩
  | succ i ih =>
    obtain ⟨r, le⟩ := ih
    obtain ⟨s, sub⟩ := good k i
    rw [partialSup_succ, b.map_sup, inf_sup_right]
    exact ⟨max s r, sup_le (sub.trans (mono k (le_max_left _ _)))
      (le.trans (mono k (le_max_right _ _)))⟩

variable {U : ℕ → ℕ → X} (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (up : ∀ k, Monotone (U k)) (full : ∀ k, D ≤ b (σSup (U k)))

include faith bool up full in
/-- Fix a schedule for each nonempty region, without requiring it
to be observable. -/
theorem reserve (E : B) :
    ∃ (F : B) (g : ℕ → ℕ), F ≤ E ⊓ D ∧ (E ⊓ D ≠ ⊥ → F ≠ ⊥) ∧
      ∀ k, F ≤ b (U k (g k)) := by
  classical
  obtain ⟨a, _, ok⟩ := boolean_deadlines faith bool
    (U := fun k n => b (U k n)) (D := D)
    (fun k _ _ h => b.monotone (up k h))
    (fun k => (full k).trans (b.map_σSup _).le) (show (0 : ℝ) < 1 from one_pos)
  have ex : ∃ i, E ⊓ D ≠ ⊥ → cells a i ⊓ (E ⊓ D) ≠ ⊥ := by
    by_cases z : E ⊓ D = ⊥
    · exact ⟨0, fun ne => (ne z).elim⟩
    by_contra! all
    apply z
    rw [← top_inf_eq (E ⊓ D), ← show σSup (cells a) = ⊤ from ReportFamily.label_cover a,
      SigmaFrame.σSup_inf_eq, funext (fun i => (all i).2), σSup_const]
  obtain ⟨i, hit⟩ := ex
  choose g le using ok i
  exact ⟨_, g, inf_le_right, hit, fun k => (inf_le_inf_left _ inf_le_right).trans (le k)⟩

variable (bounded : ∀ k n, ∃ r, b (U k n) ⊓ D ≤ v k r)
    (bad : ∀ V, b V ⊓ D ≠ ⊥ → ∃ k, ∀ n, ¬ b V ⊓ D ≤ v k n)

include faith bool up full bounded bad in
theorem late_rows (W : ℕ → X) :
    ∃ (r K : ℕ → ℕ → ℕ), ∀ i j, b (W i) ⊓ D ≠ ⊥ → j ≤ K i j ∧
      ∀ n, ¬ b (W i ⊓ initial U (r i) j) ⊓ D ≤ v (K i j) n := by
  choose F r sub hit all using fun i => reserve faith bool up full (b (W i))
  have ex (i j) : ∃ k, b (W i) ⊓ D ≠ ⊥ → j ≤ k ∧
      ∀ n, ¬ b (W i ⊓ initial U (r i) j) ⊓ D ≤ v k n := by
    by_cases z : b (W i) ⊓ D = ⊥
    · exact ⟨0, fun ne => (ne z).elim⟩
    have nz : b (W i ⊓ initial U (r i) j) ⊓ D ≠ ⊥ := by
      rw [b.map_inf, inf_right_comm]
      exact fun e => hit i z (bot_unique ((le_inf (sub i)
        (le_prefix fun k _ => all i k)).trans e.le))
    obtain ⟨k, h⟩ := bad _ nz
    refine ⟨k, fun _ => ⟨le_of_not_gt fun lt => ?_, h⟩⟩
    obtain ⟨n, le⟩ := bounded k (r i k)
    exact h n ((inf_le_inf_right D (b.monotone
      (inf_le_right.trans (prefix_le U (r i) lt)))).trans le)
  choose K test using ex
  exact ⟨r, K, test⟩

include faith bool up full in
/-- Retain witnesses to the failure of every requested bound. At
stage k only the finitely many requests indexed by i,j ≤ k are due. -/
theorem reserves (T : ℕ → ℕ → B) :
    ∃ (base : ℕ → ℕ) (F : B) (L : ℕ → ℕ → B),
      F ≤ D ∧ (D ≠ ⊥ → F ≠ ⊥) ∧ (∀ k, F ≤ b (U k (base k))) ∧
      ∀ i j, L i j ≤ T i j ⊓ D ∧ (T i j ⊓ D ≠ ⊥ → L i j ≠ ⊥) ∧
        ∀ k, i ≤ k → j ≤ k → L i j ≤ b (U k (base k)) := by
  obtain ⟨F, g, le, nz, all⟩ := reserve faith bool up full ⊤
  choose L h sub hit ok using fun i j => reserve faith bool up full (T i j)
  let base k := max (g k) ((Finset.range (k+1)).sup fun i =>
    (Finset.range (k+1)).sup fun j => h i j k)
  refine ⟨base, F, L, le.trans inf_le_right, by simpa using nz, fun k =>
    (all k).trans (b.monotone (up k (le_max_left _ _))), fun i j =>
      ⟨sub i j, hit i j, fun k li lj => (ok i j k).trans (b.monotone (up k ?_))⟩⟩
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (f := fun i =>
    (Finset.range (k+1)).sup fun j => h i j k) (Finset.mem_range.mpr (Nat.lt_succ_of_le li)))
  exact Finset.le_sup (f := fun j => h i j k) (Finset.mem_range.mpr (Nat.lt_succ_of_le lj))

def read (K : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (j : ℕ) :=
  (Finset.range (j+1)).sup fun i => g (K i j)

include faith bool up full bounded bad in
theorem every_part (basis : Certification.HasBasis X) (live : D ≠ ⊥)
    (mono : ∀ k, Monotone (v k)) :
    ∃ K, ∀ f : ℕ → ℕ, ∃ E ≤ D, E ≠ ⊥ ∧ (∀ k, ∃ n, E ≤ v k n) ∧
      ∀ V, b V ⊓ E ≠ ⊥ → ∀ g : ℕ → ℕ, (∀ᶠ k in atTop, b V ⊓ E ≤ v k (g k)) →
        ∀ᶠ j in atTop, f j < read K g j := by
  classical
  obtain ⟨W, detect⟩ := basis
  obtain ⟨r, K, late⟩ := late_rows faith bool up full bounded bad W
  refine ⟨K, fun f => ?_⟩
  choose N pair using fun i j => bool.exists_isCompl (v (K i j) (f j))
  let T i j := b (W i ⊓ initial U (r i) j) ⊓ N i j
  obtain ⟨base, F, L, inside, nz, safe, keep⟩ := reserves faith bool up full T
  have pick (i) (V : X) : ∃ t, b (W i ⊓ V) ⊓ D ≠ ⊥ →
      W t ≤ W i ⊓ V ∧ b (W t) ⊓ D ≠ ⊥ := by
    by_cases z : b (W i ⊓ V) ⊓ D = ⊥
    · exact ⟨0, fun ne => (ne z).elim⟩
    obtain ⟨t, good⟩ := basis_hit_sub b detect z
    exact ⟨t, fun _ => good⟩
  choose t inner using pick
  obtain ⟨g, low, due⟩ := diagonal U base r t
  obtain ⟨E, ⟨sub, all⟩, maxE⟩ := greatest_of_σSup faith
    (fun A => A ≤ D ∧ ∀ k, A ≤ b (U k (g k)))
    ⟨F, inside, fun k => (safe k).trans (b.monotone (up k (low k)))⟩
    (fun a h => ⟨σSup_le _ _ fun i => (h i).1, fun k => σSup_le _ _ fun i => (h i).2 k⟩)
  refine ⟨E, sub, fun z => nz live (bot_unique ((maxE F ⟨inside, fun k =>
    (safe k).trans (b.monotone (up k (low k)))⟩).trans z.le)), fun k => ?_, ?_⟩
  · obtain ⟨s, le⟩ := bounded k (g k)
    exact ⟨s, (le_inf (all k) sub).trans le⟩
  intro V hit h tail
  obtain ⟨m, after⟩ := eventually_atTop.mp tail
  obtain ⟨i, within, meet⟩ := basis_hit_sub b detect hit
  let a := t i (initial U g i)
  have enter : b (W i ⊓ initial U g i) ⊓ D ≠ ⊥ := by
    rw [b.map_inf]
    exact fun z => meet (bot_unique ((le_inf (le_inf inf_le_left
      (inf_le_right.trans (le_prefix fun j _ => all j))) (inf_le_right.trans sub)).trans z.le))
  obtain ⟨small, yes⟩ := inner i (initial U g i) enter
  change W a ≤ W i ⊓ initial U g i at small
  refine eventually_atTop.mpr ⟨max a m, fun j ge => ?_⟩
  obtain ⟨aj, mj⟩ := max_le_iff.mp ge
  obtain ⟨jk, fail⟩ := late a j yes
  obtain ⟨part, pos, later⟩ := keep a j
  have good : L a j ≤ b (W a ⊓ initial U (r a) j) :=
    part.trans (inf_le_left.trans inf_le_left)
  have big : L a j ≤ E := by
    refine maxE _ ⟨part.trans inf_le_right, fun k => ?_⟩
    rcases lt_or_ge k j with lt | jle
    · rcases lt_or_ge k i with before | ready
      · exact good.trans (b.monotone
          (inf_le_left.trans (small.trans (inf_le_right.trans (prefix_le U g before)))))
      exact good.trans (b.monotone (inf_le_right.trans
        ((prefix_le _ _ lt).trans (up k (due i k ready)))))
    exact (later _ (aj.trans jle) jle).trans (b.monotone (up k (low _)))
  have ne := pos (by
    unfold T
    rw [inf_right_comm]
    exact fun z => fail (f j) ((pair a j).symm.disjoint_left_iff.mp (disjoint_iff.mpr z)))
  have incl : L a j ≤ b V ⊓ E := le_inf (good.trans (b.monotone
    (inf_le_left.trans (small.trans (inf_le_left.trans within))))) big
  have lt : f j < h (K a j) := by
    by_contra! soon
    have le : L a j ≤ v (K a j) (f j) :=
      incl.trans ((after _ (mj.trans jk)).trans (mono _ soon))
    exact ne (bot_unique ((le_inf le (part.trans
      (inf_le_left.trans inf_le_right))).trans (pair a j).inf_eq_bot.le))
  exact lt.trans_le (Finset.le_sup (f := fun i => h (K i j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le aj)))

include faith bool bad in
/-- Force any rate on every nonempty relative report inside one
event which itself has answers to all rows. -/
theorem pieces (basis : Certification.HasBasis X) (live : D ≠ ⊥)
    (mono : ∀ k, Monotone (v k)) (rows : ∀ k, D ∈ saturate b (oneMember (v k))) :
    ∃ K, ∀ f : ℕ → ℕ, ∃ E ≤ D, E ≠ ⊥ ∧ (∀ k, ∃ n, E ≤ v k n) ∧
      ∀ V, b V ⊓ E ≠ ⊥ → ∀ g : ℕ → ℕ, (∀ᶠ k in atTop, b V ⊓ E ≤ v k (g k)) →
        ∀ᶠ j in atTop, f j < read K g j := by
  obtain ⟨T, m, c, l⟩ := masks mono rows
  exact every_part faith bool m c l bad basis live mono

end Slow
end
end LocaleLean.Integration.EventTask
