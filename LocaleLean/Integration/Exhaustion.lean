/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegionCut
import LocaleLean.Integration.FiniteImplications

/-! # Finite differences of a σ-finite law

Choose any increasing exhaustion by opens of finite price, starting
at bottom. Successive differences are complemented and disjoint in
the region lattice. Their laws sum to the original law. Each extension
of a difference law must be concentrated on its own difference.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

structure Exhaustion (μ : SigmaValuation X) where
  u : ℕ → X
  start : u 0 = ⊥
  mono : Monotone u
  full : σSup u = ⊤
  fin (n) : μ (u n) ≠ ∞

def exhaustion (μ : SigmaValuation X) [μ.IsSigmaFiniteValuation] : Exhaustion μ := by
  let ex := IsSigmaFiniteValuation.exists_cover (μ := μ)
  let v := ex.choose
  have m : Monotone v := ex.choose_spec.1
  have l : σSup v = ⊤ := ex.choose_spec.2.1
  have k : ∀ n, μ (v n) ≠ ∞ := ex.choose_spec.2.2
  let u := fun n : ℕ => match n with
    | 0 => (⊥ : X)
    | i+1 => v i
  refine ⟨u,rfl,monotone_nat_of_le_succ ?_,top_unique ?_,?_⟩
  · rintro (_|i)
    · exact bot_le
    exact m (Nat.le_succ i)
  · exact l.ge.trans (σSup_le _ _ fun i => le_σSup u (i+1))
  rintro (_|i)
  · change μ ⊥ ≠ ∞
    simp
  exact k i

theorem finite_supported {θ : FiniteLaw X} {ρ : SigmaValuation (SigmaSublocale X)}
    (e : ρ.onOpens = θ.val) {A B : SigmaSublocale X} (c : IsCompl A B)
    (l : θ.carrier ≤ A) (Z : SigmaSublocale X) : ρ (Z ⊓ A) = ρ Z := by
  have := finite_of_agree e
  have k : B ∈ ρ.zeros := (ρ.carrier_le_iff c).mp (by
    have eq : ρ.openLaw = θ := FiniteLaw.ext fun _ => DFunLike.congr_fun e _
    rwa [eq])
  have z : ρ (Z ⊓ B) = 0 := ρ.zeros_lower inf_le_right k
  simpa only [cut_apply,z,add_zero] using ρ.cut_add c Z

namespace Exhaustion
variable (E : Exhaustion μ)

def stage (n : ℕ) : FiniteLaw X :=
  ⟨μ.restrict (E.u n),μ.restrict_isFiniteValuation _ (E.fin n)⟩

@[simp] theorem stage_apply (n) (x : X) : E.stage n x = μ (E.u n ⊓ x) := rfl

theorem stage_le (n) : (E.stage n).carrier ≤ openSub (E.u n) := by
  apply carrier_le.mpr
  intro a b (r : a ⊓ E.u n = b ⊓ E.u n)
  rw [stage_apply,stage_apply,inf_comm,r,inf_comm]

def shell (n : ℕ) := openSub (E.u (n+1)) ⊓ closedSub (E.u n)
def outside (n : ℕ) := closedSub (E.u (n+1)) ⊔ openSub (E.u n)

theorem comp (n) : IsCompl (E.shell n) (E.outside n) :=
  (openSub_isCompl_closedSub _).inf_sup (closedSub_isCompl_openSub _)

theorem apart {i j} (h : i ≠ j) : Disjoint (E.shell i) (E.shell j) := by
  have step (a b : ℕ) (l : a < b) : Disjoint (E.shell a) (E.shell b) :=
    (openSub_isCompl_closedSub (E.u b)).disjoint.mono
      (inf_le_left.trans (openSub_mono (E.mono l))) inf_le_right
  exact (lt_or_gt_of_ne h).elim (step _ _) fun l => (step _ _ l).symm

def incrementLaw (n : ℕ) : FiniteLaw X := (E.stage (n+1)).part (closedSub (E.u n))

theorem carrier_le_shell (n) : (E.incrementLaw n).carrier ≤ E.shell n :=
  le_inf ((carrier_mono (part_le _ _)).trans (E.stage_le _)) (part_carrier _ _)

theorem step (n) : E.stage n + E.incrementLaw n = E.stage (n+1) := by
  have l := E.mono (Nat.le_succ n)
  have r : (E.stage (n+1)).part (openSub (E.u n)) = E.stage n := by
    apply FiniteLaw.ext
    intro x
    rw [part_open,stage_apply,stage_apply,← inf_assoc,inf_eq_right.mpr l]
  have k := openSub_isCompl_closedSub (E.u n)
  have t := (E.stage (n+1)).part_modular (openSub (E.u n)) (closedSub (E.u n))
  rw [r,k.sup_eq_top,k.inf_eq_bot,part_bot,part_top,zero_add] at t
  exact t

theorem increment_apply (n) (x : X) :
    E.incrementLaw n x = μ (E.u (n+1) ⊓ x) - μ (E.u n ⊓ x) := by
  have e := congrArg (fun θ : FiniteLaw X => θ x) (E.step n)
  change E.stage n x + E.incrementLaw n x = E.stage (n+1) x at e
  rw [add_comm] at e
  exact (ENNReal.sub_eq_of_eq_add ((E.stage n).ne_top x) e.symm).symm

theorem sum_increments (n) (x : X) :
    ∑ i ∈ Finset.range n, E.incrementLaw i x = E.stage n x := by
  induction n with
  | zero => simp [E.start]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    exact congrArg (fun θ : FiniteLaw X => θ x) (E.step n)

theorem tsum_increments (x : X) : ∑' i, E.incrementLaw i x = μ x := by
  rw [ENNReal.tsum_eq_iSup_nat]
  simp only [sum_increments,stage_apply]
  have eq := μ.σcontinuous (f := fun i => E.u i ⊓ x)
    (fun _ _ h => inf_le_inf_right x (E.mono h))
  rw [← SigmaFrame.σSup_inf_eq,E.full,top_inf_eq] at eq
  exact eq.symm

end Exhaustion

end SigmaValuation
end
