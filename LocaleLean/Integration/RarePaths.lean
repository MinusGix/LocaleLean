/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareStages

/-! # Passing to the limit along a binary tree of open bounds -/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {u v w z : X}
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))
namespace Fusion
variable (a : Node Y K) {R T : ℕ → SigmaSublocale X} {x : ℕ → X}
  (m : ℕ → Node Y K → Bool → Node Y K)
  (h : ∀ i t, Step t (R i) (x i) (T i) (m i t))

open Classical in
def path (s : Set ℕ) : ℕ → Node Y K
  | 0 => a
  | i+1 => m i (path s i) (decide (i ∈ s))

def limit (s : Set ℕ) : X := σSup fun i => (path a m s i).lo

theorem below (s : Set ℕ) (i : ℕ) : (path a m s i).lo ≤ limit a m s :=
  le_σSup (fun j => (path a m s j).lo) i

include h

theorem above (s : Set ℕ) (i : ℕ) : limit a m s ≤ (path a m s i).hi := by
  have up : Monotone fun j => (path a m s j).lo :=
    monotone_nat_of_le_succ fun j => (h j _).up _
  have dn : Antitone fun j => (path a m s j).hi :=
    antitone_nat_of_succ_le fun j => (h j _).down _
  exact σSup_le _ _ fun j => (up (le_max_left j i)).trans
    ((path a m s _).inside.trans (dn (le_max_right j i)))

theorem along (s : Set ℕ) :
    limit a m s ≠ ⊤ ∧ (∀ i, T i ≤ openSub (limit a m s)) ∧
      ∀ i, R i ⊓ openSub (x i) ≤ openSub (limit a m s) →
        ∃ u, D u ≤ Y ∧ R i ⊓ openSub (x i) ≤ openSub u ∧ u ≤ limit a m s := by
  classical
  refine ⟨fun e => (path a m s 0).proper (top_unique (e.ge.trans
    (above a m h s 0))),fun i => ?_, fun i l => ?_⟩
  · exact ((h i (path a m s i)).cover (decide (i ∈ s))).trans (openSub_mono
      (below a m s (i+1)))
  · exact ⟨_,(path a m s i).clear,(h i _).keep (decide (i ∈ s))
      (l.trans (openSub_mono (above a m h s (i+1)))),below a m s i⟩

theorem split (s t : Set ℕ) (d : s ≠ t) :
    K ≤ openSub (limit a m s) ⊔ openSub (limit a m t) := by
  classical
  by_contra k
  have atNode (i : ℕ) (e : path a m s i = path a m t i) : i ∈ s ↔ i ∈ t := by
    have l := openSub_mono (below a m s (i+1))
    have r := openSub_mono (below a m t (i+1))
    rw [path,e] at l
    rw [path] at r
    have w := (h i (path a m t i)).divide
    constructor
    · intro u
      by_contra v
      simp only [u,decide_true] at l
      simp only [v,decide_false] at r
      exact k (w.trans ((sup_le_sup r l).trans_eq (sup_comm _ _)))
    · intro v
      by_contra u
      simp only [u,decide_false] at l
      simp only [v,decide_true] at r
      exact k (w.trans (sup_le_sup l r))
  have same (i : ℕ) : path a m s i = path a m t i := by
    induction i with
    | zero => rfl
    | succ i p => simp only [path,p,atNode i p]
  exact d (Set.ext fun i => atNode i (same i))

end Fusion

end SigmaValuation.RegularAvoidance
end
