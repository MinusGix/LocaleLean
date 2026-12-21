/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasuredArrow

/-! # Abstract diagrams on one order of exceptions

The axioms are stated with no σ-frame of observations or valuation
given. A common shift marking suffices. For exact coin exceptions
they recover a directed system of measured embeddings and conversely.
-/

namespace Order
variable {P ι : Type*} [PartialOrder P] [Preorder ι]

structure ExceptionDiagram (ι : Type*) [Preorder ι] (s : P ≃o P) where
  arrow : ∀ {i j : ι}, i ≤ j → P → P
  acts : ∀ {i j} (h : i ≤ j), MeasuredArrow s (arrow h)
  refl : ∀ i, arrow (le_refl i) = id
  comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k), arrow l ∘ arrow h = arrow (h.trans l)
  start : Nonempty ι
  upper : ∀ a : ℕ → ι, ∃ j, ∀ n, a n ≤ j

variable {s : P ≃o P}

/-- The tests at i which no further transition sends to bottom. -/
def ExceptionDiagram.live (T : ExceptionDiagram ι s) (i : ι) : Set P :=
  {p | ∀ j, ∀ h : i ≤ j, ¬ IsBot (T.arrow h p)}

end Order

open Order SigmaSublocale SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
universe u
variable {ι : Type u} [Preorder ι] {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y}
namespace CoinSystem
open NullPieces.Coordinates
variable {D : CoinSystem ι} {i j k : ι} (r : Priced D)
  (T : ExceptionDiagram ι step)

def Priced.edge (r : Priced D) (l : i ≤ j) : Exact → Exact := pullExact (D.step l) (r l)

theorem Priced.acts (l : i ≤ j) : Acts (r.edge l) (D.step l) :=
  ⟨r l,fun _ => rfl⟩

def diagram (r : Priced D) : ExceptionDiagram ι step where
  arrow := fun {_ _} l => r.edge l
  acts := fun {_ _} l => (r.acts l).allowed
  refl i := (r.acts (le_refl i)).action_unique (D.refl i ▸ acts_id)
  comp h l := ((r.acts h).comp (r.acts l)).action_unique (by rw [D.comp]; exact r.acts _)
  start := D.start
  upper := D.upper

def decode (T : ExceptionDiagram ι step) (h : i ≤ j) : X →σ X :=
  ((allowed_iff _).mp (T.acts h)).exists.choose

theorem decoded (h : i ≤ j) : Acts (T.arrow h) (decode T h) :=
  ((allowed_iff _).mp (T.acts h)).exists.choose_spec

def system (T : ExceptionDiagram ι step) : CoinSystem ι where
  step := fun {_ _} l => decode T l
  inj := fun {_ _} l => (⟨_,(decoded T l).price⟩ : CoinCopy μ).injective
  refl i := (decoded T (le_refl i)).unique (by rw [T.refl]; exact acts_id)
  comp h l := ((decoded T h).comp (decoded T l)).unique (by rw [T.comp]; exact decoded T _)
  start := T.start
  upper := T.upper

theorem priced : Priced (system T) := fun {_ _} h => (decoded T h).price

theorem read_back (l : i ≤ j) : (diagram (priced T)).arrow l = T.arrow l :=
  (Priced.acts (priced T) l).action_unique (decoded T l)

theorem bot_iff (p : Exact) : IsBot p ↔ p.val.val = ⊥ :=
  ⟨fun k => bot_unique (k (ExactChange.zero μ)),fun l _ => l.le.trans bot_le⟩

theorem live (i : ι) : (diagram r).live i = persistent D i := by
  ext p
  exact forall_congr' fun j => forall_congr' fun h : i ≤ j =>
    not_congr (bot_iff ((diagram r).arrow h p))

theorem live_system (i : ι) : T.live i = persistent (system T) i := by
  rw [← live (priced T)]
  ext p
  unfold ExceptionDiagram.live
  simp only [Set.mem_ofPred_eq,read_back]

end CoinSystem
end CantorSpace
end
