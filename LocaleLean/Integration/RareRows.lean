/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BlockCodes
import LocaleLean.Integration.CountableObstruction

/-! # Countably many rows and continuum many possible labels

Each cell has two disjoint infinite collections of rare events. A
region requires an occurrence in every cell. In each row a real label
forbids one collection per cell. On the region two distinct labels
cannot both hold on the same row.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces.Rows
open BlockCodes NoAlarm SigmaValuation.ExactChange
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "Q" => Exact

def slotId (k : ℕ) (b : Bool) (t : ℕ) :=
  Nat.pair k (Nat.pair (if b then 1 else 0) t)

theorem same {k j b d t u} (e : slotId k b t = slotId j d u) : k = j ∧ b = d := by
  obtain ⟨h,l⟩ := Nat.pair_eq_pair.mp e
  have a := (Nat.pair_eq_pair.mp l).1
  exact ⟨h,by cases b <;> cases d <;> simp_all⟩

def cell (k : ℕ) : X := alarmFor {j | ∃ b t, j = slotId k b t}

theorem hit (k b t) : event (slotId k b t) ≤ cell k :=
  (alarm_le _ _).mp le_rfl _ ⟨b,t,rfl⟩

open Classical in
def bit (r : Set ℕ) (i : ℕ) : Bool := decide (i ∈ r)

def forbidden (n : ℕ) (r : Set ℕ) : Set ℕ :=
  {j | ∃ i t, j = slotId (Nat.pair n i) (bit r i) t}

def alarm (r : Set ℕ) (n : ℕ) := alarmFor (forbidden n r)

theorem different {r s : Set ℕ} (h : r ≠ s) (n : ℕ) :
    ∃ k, cell k ≤ alarm r n ⊔ alarm s n := by
  classical
  obtain ⟨i,l⟩ := not_forall.mp (mt Set.ext h)
  have d : bit r i ≠ bit s i := by simpa [bit] using l
  refine ⟨Nat.pair n i,(alarm_le _ _).mpr ?_⟩
  rintro _ ⟨b,t,rfl⟩
  rcases show b = bit r i ∨ b = bit s i by
    cases b <;> cases h₁ : bit r i <;> cases h₂ : bit s i <;> simp_all with a|a
  · rw [a]
    exact le_sup_of_le_left ((alarm_le _ _).mp le_rfl _ ⟨i,t,rfl⟩)
  rw [a]
  exact le_sup_of_le_right ((alarm_le _ _).mp le_rfl _ ⟨i,t,rfl⟩)

/-- The same label space is used in each row. -/
def allCells : L := ⨅ k, openSub (cell k)

theorem allCells_zero : (μ).outerSub allCells = 0 := by
  have h : allCells ≤ TailLaw.infinitelyOften event := by
    apply SigmaSublocale.le_iInf
    intro n
    refine (_root_.iInf_le (fun i => openSub (cell i)) n).trans (openSub_mono ?_)
    apply (alarm_le _ _).mpr
    rintro _ ⟨b,t,rfl⟩
    have l : n ≤ slotId n b t := Nat.left_le_pair _ _
    obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,add_comm]
    exact le_σSup (fun i => event (i+n)) a
  exact le_zero_iff.mp (((μ).outerSub_mono h).trans
    (TailLaw.borel_cantelli (by rw [total]; simp)).le)

def every : Q := ⟨⟨allCells,allCells_zero⟩,⟨cell,(SigmaSublocale.iInf_eq_sInf _).symm⟩⟩

def missing (r : Set ℕ) : Q :=
  cut every (σSup fun n => Delta.positive (alarm r n))

theorem missing_eq (r) :
    (missing r).val.val = (⨅ n, openSub (alarm r n)) ⊓ allCells := rfl

end CantorSpace.NullPieces.Rows
end
