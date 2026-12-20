/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ForcingMap
import LocaleLean.Integration.RowAccess

/-! # One surviving test with all missing-label tests eliminated

A condition specifies a mask and an open consistent with it. Extensions
may add restrictions and shrink the open. Every cell can be hit on a
refinement, and each prescribed label can be installed in a fresh row.
Every other label is kept out on all rows.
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

structure Condition (R : Set (Set ℕ)) where
  banned : Set ℕ
  openPart : X
  good : Mask banned
  other : outside R banned
  live : ¬ openPart ≤ alarmFor banned

namespace Condition
variable {R : Set (Set ℕ)} (p : Condition R)

instance : Preorder (Condition R) where
  le p q := p.openPart ≤ q.openPart ∧ q.banned ⊆ p.banned
  le_refl _ := ⟨le_rfl,Set.Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,k.2.trans h.2⟩

instance : Nonempty (Condition R) :=
  ⟨⟨∅,⊤,⟨fun _ => ⟨false,fun _ h => h⟩,⟨0,fun _ _ _ _ _ h => h⟩⟩,
    fun _ _ _ => ⟨0,fun _ h => h⟩,fun h => alarm_proper ∅ (top_unique h)⟩⟩

theorem refineAt (a : X) (l : ¬ p.openPart ⊓ a ≤ alarmFor p.banned) :
    ∃ q ≤ p, q.openPart ≤ a :=
  ⟨⟨_,_,p.good,p.other,l⟩,⟨inf_le_left,Set.Subset.rfl⟩,inf_le_right⟩

def model (R : Set (Set ℕ)) : SigmaFrame.ForcingMap (Condition R) X where
  test := ⟨openPart,fun _ _ h => h.1⟩
  ne p e := p.live (le_of_eq_of_le e bot_le)
  covers p u h := by
    change p.openPart ≤ σSup u at h
    by_contra! t
    apply p.live
    rw [← inf_eq_left.mpr h,SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro n
    by_contra l
    obtain ⟨q,k,b⟩ := p.refineAt (u n) l
    exact t q k n b

theorem all (R : Set (Set ℕ)) : pullback (model R).hom allCells = ⊤ :=
  (model R).forces cell fun k q => q.refineAt _ (q.good.meets q.live k)

theorem install (r : Set ℕ) (a : r ∈ R) :
    ∃ q ≤ p, ∃ n, ∀ t ≤ q, ¬ t.openPart ≤ alarm r n := by
  obtain ⟨N,f⟩ := p.good.fresh
  obtain ⟨n,l,b⟩ := eventually_free _ _ p.live r N
  let S := p.banned ∪ forbidden n r
  have v : ¬ p.openPart ≤ alarmFor S := by
    intro h
    apply b
    refine h.trans ((alarm_le _ _).mpr ?_)
    rintro j (e|e)
    · exact le_sup_of_le_left ((alarm_le _ _).mp le_rfl j e)
    exact le_sup_of_le_right ((alarm_le _ _).mp le_rfl j e)
  refine ⟨⟨S,p.openPart,p.good.add r n (f n l),p.other.add a (f n l),v⟩,
    ⟨le_rfl,Set.subset_union_left⟩,n,?_⟩
  intro t w d
  exact t.live (d.trans ((alarm_le _ _).mpr fun i m =>
    (alarm_le _ _).mp le_rfl i (w.2 (Or.inr m))))

theorem none_missing {r : Set ℕ} (k : r ∈ R) :
    pullback (model R).hom (missing r).val.val = ⊥ := by
  rw [missing_eq,(coframe_pullback _).map_inf,
    (model R).rejects (alarm r) (fun q => q.install r k),bot_inf_eq]

theorem other_missing {r : Set ℕ} (k : r ∉ R) :
    pullback (model R).hom (missing r).val.val = ⊤ := by
  rw [missing_eq,(coframe_pullback _).map_inf,Condition.all,inf_top_eq]
  exact (model R).forces (alarm r) fun n q => q.refineAt _ (q.other.meets k q.live n)

end Condition

open Condition

def records (R : Set (Set ℕ)) (S : Set Exact) :=
  every ∈ S ∧ ∀ r, missing r ∉ S ↔ r ∈ R

def forced (R : Set (Set ℕ)) := survivors μ (pullback (model R).hom)

theorem possible (R) : Order.Survival (forced R) :=
  necessary random_fitted (coframe_pullback (model R).hom) μ

theorem recorded (R) : records R (forced R) := by
  have n := SigmaFrame.ForcingMap.inhabited_top (Condition R)
  constructor
  · change pullback (model R).hom allCells ≠ ⊥
    rwa [Condition.all]
  intro r
  refine ⟨fun k => by_contra fun d => k ?_,fun k m => m (none_missing k)⟩
  change pullback (model R).hom (missing r).val.val ≠ ⊥
  rwa [other_missing d]

abbrev pattern := forced Set.univ

theorem allowed : Order.Survival pattern := possible _

theorem retained : every ∈ pattern := (recorded _).1

theorem lost (r : Set ℕ) : missing r ∉ pattern :=
  ((recorded _).2 r).mpr (Set.mem_univ _)

end CantorSpace.NullPieces.Rows
end
