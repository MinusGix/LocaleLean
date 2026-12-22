/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Located
import LocaleLean.Constructive.Principles

/-! # From strategies to finite sets of maps

A strategy for leaving an open may split it into infinitely many parts. To replace it by one
finite list of maps, each split has to be cut off after finitely many parts. The place to cut
is where the measure passes certain fractions for the first time. There is at most one such
place for each fraction, but it need not be known whether there is one. It is a partial number.

So finite lists suffice if partial numbers are bounded (`Exits.finiteExits_of_bounded`). Without
any principle it is still absurd that no finite list suffices (`Exits.not_not_finite`).
`LocaleLean.Constructive.UniformExit` shows that the principle is also necessary.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

namespace LowerValuation
open LowerReal
variable {X ι : Type*} [SigmaFrame X] {μ : LowerValuation X} {a : ι → X →σ X} {U W : X}
  {O : Prop → Prop}

theorem mono_seq {f : ℕ → X} (up : ∀ n, f n ≤ f (n + 1)) {i j : ℕ} (h : i ≤ j) : f i ≤ f j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (up _)

/-- **An increasing union can be cut off** so that little measure is lost. The bound on the loss
is only claimed up to a double negation. -/
theorem cut (B : Bounds O) (fin : μ.Finite) {f : ℕ → X} (up : ∀ n, f n ≤ f (n + 1)) (n : ℕ) :
    O (∃ N, ¬ ¬ μ (σSup f) ≤ μ (f N) + tiny n) := by
  obtain ⟨A, hA⟩ := fin
  let K := (A * 2 ^ (n + 1)).toNat + 1
  -- The stage at which the measure first exceeds a given fraction is a partial number.
  let P (k i : ℕ) : Prop := (μ (f i)).lt (n + 1) k ∧ ∀ j, j < i → ¬ (μ (f j)).lt (n + 1) k
  have one (k i j : ℕ) (hi : P k i) (hj : P k j) : i = j := by
    rcases Nat.lt_trichotomy i j with l | l | l
    exacts [(hj.2 i l hi.1).elim, l, (hi.2 j l hj.1).elim]
  refine B.bind (B.all P one K) fun ⟨N, hN⟩ => B.unit ⟨N, fun no => ?_⟩
  have grow (r : ℕ) : r ≤ K → ¬ ¬ (μ (f N)).lt (n + 1) (r - 1) := by
    induction r with
    | zero => exact fun _ h => h (recast ((μ (f N)).neg _) rfl (by omega))
    | succ r ih =>
      intro hr h
      refine ih (Nat.le_of_succ_le hr) fun hy => no (le_add_tiny (j := r - 1) ?_ hy)
      intro hx
      have hx : (μ (σSup f)).lt (n + 1) r := (μ (σSup f)).down hx (by omega)
      obtain ⟨i, hi⟩ := μ.cont' f up _ _ hx
      refine not_not_first (P := fun i => (μ (f i)).lt (n + 1) r) hi fun ⟨m, hm, first⟩ => h ?_
      exact recast (μ.mono (mono_seq up (Nat.le_of_lt (hN r hr m ⟨hm, first⟩))) _ _ hm) rfl
        (by omega)
  refine grow K (Nat.le_refl _) fun h => hA ?_
  refine ((μ ⊤).lift 0 (n + 1) A).mpr
    (recast ((μ ⊤).down (μ.mono le_top _ _ h) ?_) (by omega) rfl)
  have := Int.self_le_toNat (A * 2 ^ (n + 1))
  change A * 2 ^ (n + 1) ≤ (((A * 2 ^ (n + 1)).toNat + 1 : ℕ) : ℤ) - 1
  omega

/-- A strategy can be replaced by one finite list for each precision, if partial numbers are
bounded in the sense of `O`. -/
theorem _root_.Constructive.Leaves.finite (B : Bounds O) (fin : μ.Finite) {x : X}
    (h : Leaves a U W x) :
    ∀ n, O (∃ l : List ι, ¬ ¬ μ (x ⊓ stays a U l ⊔ W) ≤ μ W + tiny n) := by
  induction h with
  | stop hx =>
    exact fun n => B.unit ⟨[], fun k => k
      ((μ.mono (sup_le (inf_le_left.trans hx) le_rfl)).trans (le_add _ _))⟩
  | step i _ ih =>
    refine fun n => B.bind (ih n) fun ⟨l, hl⟩ => B.unit ⟨i :: l, ?_⟩
    rwa [stays, ← inf_assoc]
  | @split s x hx _ ih =>
    have part (m : ℕ) : ∀ n, O (∃ l : List ι,
        ¬ ¬ μ (partialSup s m ⊓ stays a U l ⊔ W) ≤ μ W + tiny n) := by
      induction m with
      | zero =>
        exact fun n => B.unit ⟨[], fun k => k
          ((μ.mono (sup_le (inf_le_left.trans bot_le) le_rfl)).trans (le_add _ _))⟩
      | succ m k =>
        exact fun n => B.bind (k (n + 1)) fun ⟨l, hl⟩ => B.bind (ih m (n + 1)) fun ⟨l', hl'⟩ =>
          B.unit ⟨l ++ l', fun no => hl fun h => hl' fun h' => no (stays_sup_le fin h h')⟩
    intro n
    refine B.bind (cut B fin (f := fun m => partialSup s m ⊔ W)
      (fun m => sup_le_sup_right le_sup_left W) (n + 1)) fun ⟨m, hm⟩ =>
      B.bind (part m (n + 1)) fun ⟨l, hl⟩ => B.unit ⟨l, fun no => hm fun h => hl fun h' => no ?_⟩
    rw [← σSup_sup_eq] at h
    refine stays_cut_le fin (hx.trans (σSup_partialSup s).ge) (le_σSup _ m) h h'

theorem Exits.finite (B : Bounds O) (fin : μ.Finite) (h : Exits μ a U) (n : ℕ) :
    O (∃ l : List ι, Small μ n (stays a U l)) := by
  obtain ⟨W, small, leave⟩ := h (n + 1)
  refine B.bind (leave.finite B fin (n + 1)) fun ⟨l, hl⟩ => B.unit ⟨l, fun k => hl fun h => ?_⟩
  exact small_of_le small ((μ.mono ((le_inf le_top le_rfl).trans le_sup_left)).trans h) k

/-- **It is never impossible to leave by one finite list of maps.** If an open can be left by
strategies, then for each precision it is absurd that no finite list of maps suffices. -/
theorem Exits.not_not_finite (fin : μ.Finite) (h : Exits μ a U) (n : ℕ) :
    ¬ ¬ ∃ l : List ι, Small μ n (stays a U l) := h.finite notNot_bounds fin n

/-- **If partial numbers are bounded then finite lists suffice.** -/
theorem Exits.finiteExits_of_bounded (pb : PartialBounded) (fin : μ.Finite) (h : Exits μ a U) :
    FiniteExits μ a U := h.finite pb.bounds fin

end LowerValuation
end Constructive
