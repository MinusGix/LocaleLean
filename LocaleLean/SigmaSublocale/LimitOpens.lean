/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.RowOpens
import LocaleLean.SigmaSublocale.LayerRule
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Order.Filter.Cofinite

/-! # Countably many rows with a limit row controlled by a filter

An open on the limit row is covered by tests which also hold on
filter-many ordinary rows. This definition only needs a σ-frame.
We allow the improper filter, which separates the limit row completely.
-/

open Filter SigmaCompleteLattice

/-- The first coordinate is the limit row. -/
def LimitOpens (F : Filter ℕ) (X : Type*) [SigmaFrame X] :=
  {p : X × RowOpens X // ∀ t b : X,
    (∀ c ≤ p.1, (∀ᶠ n in F, c ≤ p.2 n) → c ⊓ t ≤ b) → p.1 ⊓ t ≤ b}

namespace LimitOpens
variable {X : Type*} [SigmaFrame X] {F : Filter ℕ}

instance : PartialOrder (LimitOpens F X) := inferInstanceAs (PartialOrder (Subtype _))

def tip (a : LimitOpens F X) := a.val.1
def rows (a : LimitOpens F X) := a.val.2

@[ext] theorem ext {a b : LimitOpens F X} (h : tip a = tip b) (k : rows a = rows b) : a = b :=
  Subtype.ext (Prod.ext h k)

theorem test (a : LimitOpens F X) (b : X)
    (h : ∀ c ≤ tip a, (∀ᶠ n in F, c ≤ rows a n) → c ≤ b) : tip a ≤ b := by
  have le := a.property ⊤ b (fun c hc e => inf_le_left.trans (h c hc e))
  exact (inf_top_eq _).ge.trans le

/-- For a meet we may intersect the two sets of qualifying rows.
The two covers of the limit coordinate are used successively. -/
private theorem meet_test (a b : LimitOpens F X) (t d : X)
    (h : ∀ c ≤ tip a ⊓ tip b, (∀ᶠ n in F, c ≤ rows a n ⊓ rows b n) → c ⊓ t ≤ d) :
    (tip a ⊓ tip b) ⊓ t ≤ d := by
  rw [inf_assoc]
  apply a.property
  intro u hu eu
  rw [inf_left_comm]
  apply b.property
  intro v hv ev
  rw [← inf_assoc,inf_comm v u]
  exact h _ (inf_le_inf hu hv) ((eu.and ev).mono fun _ p => inf_le_inf p.1 p.2)

def rule (F : Filter ℕ) (X : Type*) [SigmaFrame X] : LayerRule X (RowOpens X) where
  holds x r := ∀ t b : X, (∀ c ≤ x, (∀ᶠ n in F, c ≤ r n) → c ⊓ t ≤ b) → x ⊓ t ≤ b
  full _ _ _ h := h _ le_rfl (Eventually.of_forall fun _ => le_top)
  empty _ _ _ _ := inf_le_left.trans bot_le
  meet {a r b s} ha hb := meet_test (F := F) ⟨(a,r),ha⟩ ⟨(b,s),hb⟩
  join {a r b s} ha hb t d h := by
    rw [inf_sup_right]
    exact sup_le (ha t d fun c l e => h c (l.trans le_sup_left)
      (e.mono fun _ le => le.trans le_sup_left))
      (hb t d fun c l e => h c (l.trans le_sup_right)
        (e.mono fun _ le => le.trans le_sup_right))
  countable {f g} mem t d h := by
    rw [SigmaFrame.σSup_inf_eq]
    exact σSup_le _ _ fun i => mem i t d fun c l e =>
      h c (l.trans (le_σSup f i)) (e.mono fun n le => le.trans (le_σSup g i n))

instance : SigmaFrame (LimitOpens F X) := inferInstanceAs (SigmaFrame (rule F X).Opens)

variable (F)
def first : LimitOpens F X →σ X where
  toFun := tip
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def rest : LimitOpens F X →σ RowOpens X where
  toFun := rows
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def diag : X →σ LimitOpens F X where
  toFun x := ⟨(x,RowOpens.diagonal x),
    fun _ _ h => h _ le_rfl (Eventually.of_forall fun _ => le_rfl)⟩
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def above (x : X) : LimitOpens F X :=
  ⟨(x,⊤),fun _ _ h => h _ le_rfl (Eventually.of_forall fun _ => le_top)⟩

def below (r : RowOpens X) : LimitOpens F X :=
  ⟨(⊥,r),fun _ _ _ => inf_le_left.trans bot_le⟩

theorem below_le {r : RowOpens X} {a : LimitOpens F X} : below F r ≤ a ↔ r ≤ rows a :=
  ⟨fun h => h.2,fun h => ⟨bot_le,h⟩⟩

theorem le_above {x : X} {a : LimitOpens F X} : a ≤ above F x ↔ tip a ≤ x :=
  ⟨fun h => h.1,fun h => ⟨h,le_top⟩⟩

theorem meet_rows (a : LimitOpens F X) : a ⊓ below F ⊤ = below F (rows a) :=
  ext (inf_bot_eq (tip a)) (inf_top_eq (rows a))

theorem join_rows (a : LimitOpens F X) : a ⊔ below F ⊤ = above F (tip a) :=
  ext (sup_bot_eq (tip a)) (sup_top_eq (rows a))

end LimitOpens
