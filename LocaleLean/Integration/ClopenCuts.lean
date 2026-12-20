/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullDetection

/-! # Exact cuts by clopen tests

A faithful finite law and a clopen-generated, pointless σ-frame suffice
to cut any clopen to any prescribed mass. The proof uses small clopen
covers and shrinking intervals of clopens. It requires no countable basis
and does not identify an arbitrary countable meet with a set intersection.
-/

namespace LocaleLean.Integration.ClopenCuts
open SigmaValuation SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- The real cost of a clopen. -/
def cost (A : Clopen X) : ℝ := (μ A.elt).toReal

theorem nonneg (A : Clopen X) : 0 ≤ cost μ A := ENNReal.toReal_nonneg

@[simp] theorem zero : cost μ ⊥ = 0 := by simp [cost]

variable [IsFiniteValuation μ]

theorem mono : Monotone (cost μ) :=
  fun _ _ h => ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono h)

theorem add (A B : Clopen X) :
    cost μ A + cost μ B = cost μ (A ⊔ B) + cost μ (A ⊓ B) := by
  unfold cost
  rw [← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _),
    ← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _), μ.modular]
  rfl

theorem compl (A : Clopen X) : cost μ A + cost μ Aᶜ = cost μ ⊤ := by
  simpa using add μ A Aᶜ

theorem split (A B : Clopen X) :
    cost μ (A ⊓ B) + cost μ (A ⊓ Bᶜ) = cost μ A := by
  rw [add, ← inf_sup_left, inf_assoc, inf_left_comm B A Bᶜ]
  simp

variable {μ} (faith : Random.IsFaithful μ)
  (gen : ClopenGenerated X) (atoms : ∀ A : SigmaSublocale X, ¬ IsAtom A)

include faith gen atoms in
/-- Countably many clopens of arbitrarily small individual cost cover top. -/
theorem cheap_cover {r : ℝ} (pos : 0 < r) :
    ∃ C : ℕ → Clopen X, (∀ i, cost μ (C i) < r) ∧ σSup (fun i => (C i).elt) = ⊤ := by
  let S := {u : X | ∃ c : Clopen X, cost μ c < r ∧ c.elt = u}
  obtain ⟨f, hf, bound⟩ := Conditioning.countable_join faith S
  have mem (i) : f i ∈ S :=
    (hf i).elim id fun e => ⟨⊥, (zero μ).trans_lt pos, e.symm⟩
  choose C small eq using mem
  refine ⟨C, small, ?_⟩
  simp_rw [eq]
  by_contra ne
  have nz := mt (SigmaSublocale.closed_eq_bot_iff (σSup f)).mp ne
  obtain ⟨u, lt, hit⟩ := μ.small_part (Conditioning.fitted_of_clopens gen) nz
    (fun P _ h => (atoms P h).elim) pos
  have le : u ≤ σSup f := by
    obtain ⟨D, h⟩ := gen u
    rw [← h]
    refine σSup_le _ _ fun i => bound _ ⟨D i, ?_, rfl⟩
    exact (ENNReal.toReal_mono (μ.measure_ne_top _)
      (μ.mono ((le_σSup (fun j => (D j).elt) i).trans h.le))).trans_lt lt
  exact hit ((closedSub_isCompl_openSub _).disjoint.mono_right
    (SigmaSublocale.openSub_mono le)).eq_bot

/-- Finite stages of a sequence of tests. -/
def start (C : ℕ → Clopen X) : ℕ → Clopen X :=
  Nat.rec ⊥ fun i D => C i ⊔ D

theorem start_eq (C : ℕ → Clopen X) (n : ℕ) :
    (start C n).elt = partialSup (fun i => (C i).elt) n := by
  induction n with
  | zero => rw [partialSup_zero]; rfl
  | succ i ih => rw [partialSup_succ, ← ih]; rfl

omit [IsFiniteValuation μ] in
theorem cost_union (C : ℕ → Clopen X) :
    μ (σSup fun i => (C i).elt) = ⨆ n, μ (start C n).elt := by
  simp_rw [start_eq]
  rw [← μ.σcontinuous (partialSup_mono _), ← σSup_eq_σSup_partialSup]


include faith gen atoms in
/-- Consecutive partial unions bracket the target with a small gap. -/
private theorem refine_cut {s r : ℝ} (pos : 0 < r) {A B : Clopen X}
    (le : A ≤ B) (lo : cost μ A ≤ s) (hi : s ≤ cost μ B) :
    ∃ D E : Clopen X, A ≤ D ∧ D ≤ E ∧ E ≤ B ∧
      cost μ D ≤ s ∧ s ≤ cost μ E ∧ cost μ E - cost μ D < r := by
  classical
  rcases hi.eq_or_lt with eq | lt
  · exact ⟨B, B, le, le_rfl, le_rfl, eq.ge, hi, by simpa⟩
  obtain ⟨C, small, cover⟩ := cheap_cover faith gen atoms pos
  let f : ℕ → Clopen X
    | 0 => A
    | i + 1 => C i ⊓ B
  have fb (i) : f i ≤ B := by
    cases i
    · exact le
    exact inf_le_right
  have upper (n) : start f n ≤ B := by
    change (start f n).elt ≤ B.elt
    rw [start_eq]
    exact (partialSup_le_σSup _ _).trans (σSup_le _ _ fb)
  have sup : σSup (fun i => (f i).elt) = B.elt := by
    refine le_antisymm (σSup_le _ _ fb) ?_
    conv_lhs => rw [← top_inf_eq B.elt, ← cover, SigmaFrame.σSup_inf_eq]
    exact σSup_le _ _ fun i => le_σSup (fun j => (f j).elt) (i + 1)
  have ex : ∃ n, s < cost μ (start f n) := by
    by_contra! bad
    apply lt.not_ge
    have ns := (nonneg μ A).trans lo
    rw [cost, ← sup, cost_union]
    have bound : (⨆ n, μ (start f n).elt) ≤ ENNReal.ofReal s := by
      refine iSup_le fun n => ?_
      rw [← ENNReal.ofReal_toReal (μ.measure_ne_top _)]
      exact ENNReal.ofReal_le_ofReal (bad n)
    simpa only [ENNReal.toReal_ofReal ns] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 from fun e => by
      have h := Nat.find_spec ex
      rw [e, show start f 0 = ⊥ from rfl, zero] at h
      exact h.not_ge ((nonneg μ A).trans lo))
  have high := Nat.find_spec ex
  rw [eq] at high
  have low := le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega))
  have nz : n ≠ 0 := by
    rintro rfl
    rw [show start f 1 = A from Clopen.ext (sup_bot_eq (a := A.elt))] at high
    exact high.not_ge lo
  refine ⟨start f n, start f (n + 1), ?_, le_sup_right, upper _, low, high.le, ?_⟩
  · change A.elt ≤ (start f n).elt
    rw [start_eq]
    exact le_partialSup (fun j => (f j).elt) (show 0 < n by omega)
  have step : cost μ (f n) < r := by
    cases n with
    | zero => exact (nz rfl).elim
    | succ k => exact (mono μ (inf_le_left : C k ⊓ B ≤ C k)).trans_lt (small k)
  change cost μ (f n ⊔ start f n) - cost μ (start f n) < r
  linarith [add μ (f n) (start f n), nonneg μ (f n ⊓ start f n)]


include faith gen atoms in
private theorem brackets {s : ℝ} (D : Clopen X) (hs : 0 ≤ s) (hd : s ≤ cost μ D) :
    ∃ A B : ℕ → Clopen X, (∀ i j, A i ≤ B j) ∧ B 0 = D ∧
      (∀ i, cost μ (A i) ≤ s ∧ s ≤ cost μ (B i)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, cost μ (B i) - cost μ (A i) < ε := by
  let I := {p : Clopen X × Clopen X // p.1 ≤ p.2 ∧ cost μ p.1 ≤ s ∧ s ≤ cost μ p.2}
  have step (i : ℕ) (p : I) : ∃ q : I,
      p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      cost μ q.val.2 - cost μ q.val.1 < 1 / (i + 1 : ℝ) := by
    obtain ⟨A, B, lo, le, hi, a, b, gap⟩ := refine_cut faith gen atoms
      (show 0 < 1 / (i + 1 : ℝ) by positivity) p.property.1 p.property.2.1 p.property.2.2
    exact ⟨⟨(A, B), le, a, b⟩, lo, hi, gap⟩
  choose next h using step
  let run : ℕ → I := Nat.rec ⟨(⊥, D), bot_le, (zero μ).le.trans hs, hd⟩ next
  let A (i : ℕ) := (run i).val.1
  let B (i : ℕ) := (run i).val.2
  have inc : Monotone A := monotone_nat_of_le_succ fun i => (h i (run i)).1
  have dec : Antitone B := antitone_nat_of_succ_le fun i => (h i (run i)).2.1
  refine ⟨A, B, fun i j => ?_, rfl, fun i => (run i).property.2, fun ε pos => ?_⟩
  · rcases Nat.le_total i j with le | le
    · exact (inc le).trans (run j).property.1
    exact (run i).property.1.trans (dec le)
  obtain ⟨i, small⟩ := exists_nat_one_div_lt pos
  exact ⟨i+1, (h i (run i)).2.2.trans small⟩

include faith gen atoms in
/-- Every mass in the closed interval can be realized by a clopen part. -/
theorem cut (D : Clopen X) {s : ℝ} (hs : 0 ≤ s) (hd : s ≤ cost μ D) :
    ∃ C : Clopen X, C ≤ D ∧ cost μ C = s := by
  obtain ⟨A, B, le, init, size, gap⟩ := brackets faith gen atoms D hs hd
  let U := σSup (fun i => (A i).elt)
  let V := σSup (fun i => (B i).compl)
  have low (i : ℕ) : (A i).elt ≤ U := le_σSup (fun j => (A j).elt) i
  have high (i : ℕ) : U ≤ (B i).elt := σSup_le _ _ fun j => le j i
  have dis : U ⊓ V = ⊥ := by
    unfold V
    rw [SigmaFrame.inf_σSup_eq]
    exact bot_unique (σSup_le _ _ fun i =>
      ((B i).isCompl'.disjoint.mono_left (high i)).le_bot)
  have full : U ⊔ V = ⊤ := by
    apply faith _ _ le_top
    apply le_antisymm (μ.le_map_top _)
    apply (ENNReal.toReal_le_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mp
    apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨i, hi⟩ := gap ε pos
    have sub : ((A i) ⊔ (B i)ᶜ).elt ≤ U ⊔ V :=
      sup_le_sup (low i) (le_σSup (fun j => (B j).compl) i)
    have ld : A i ⊓ (B i)ᶜ = ⊥ :=
      (disjoint_compl_right.mono_left (le i i)).eq_bot
    have eq := add μ (A i) (B i)ᶜ
    rw [ld, zero] at eq
    have bound : cost μ (A i ⊔ (B i)ᶜ) ≤ (μ (U ⊔ V)).toReal :=
      ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono sub)
    change cost μ ⊤ ≤ _
    linarith [compl μ (B i)]
  let C : Clopen X := ⟨U, V, IsCompl.of_eq dis full⟩
  refine ⟨C, (show U ≤ D.elt by rw [← init]; exact high 0), le_antisymm ?_ ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨i, hi⟩ := gap ε pos
    linarith [(size i).1, mono μ (show C ≤ B i from high i)]
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨i, hi⟩ := gap ε pos
  linarith [(size i).2, mono μ (show A i ≤ C from low i)]

end
end LocaleLean.Integration.ClopenCuts
