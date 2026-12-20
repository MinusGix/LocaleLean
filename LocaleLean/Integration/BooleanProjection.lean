/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.BooleanTests
import LocaleLean.Integration.FiniteLaw

/-! # Restriction to finite Boolean combinations

A constructible sublocale splits every finite law additively into
two finite laws whose carriers lie on opposite sides. The first is
the greatest law below the original carried by the test. This proves
independence of the chosen Boolean expression.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

variable {A B C D : SigmaSublocale X} {μ ν : FiniteLaw X}

structure Split (A B : SigmaSublocale X) where
  pair : IsCompl A B
  keep : FiniteLaw X → FiniteLaw X
  drop : FiniteLaw X → FiniteLaw X
  total (μ : FiniteLaw X) : keep μ + drop μ = μ
  left (μ : FiniteLaw X) : (keep μ).carrier ≤ A
  right (μ : FiniteLaw X) : (drop μ).carrier ≤ B
  add (μ ν : FiniteLaw X) : keep (μ + ν) = keep μ + keep ν

namespace Split

theorem drop_add (s : Split A B) (μ ν : FiniteLaw X) : s.drop (μ + ν) = s.drop μ + s.drop ν := by
  apply cancel (ρ := s.keep (μ + ν))
  rw [add_comm,s.total,s.add,add_comm (s.drop μ + s.drop ν),add_add_add_comm,s.total,s.total]

def swap (s : Split A B) : Split B A where
  pair := s.pair.symm
  keep := s.drop
  drop := s.keep
  total μ := (add_comm _ _).trans (s.total μ)
  left := s.right
  right := s.left
  add := s.drop_add

theorem le (s : Split A B) (μ : FiniteLaw X) : s.keep μ ≤ μ := le_iff_exists.mpr ⟨_,s.total μ⟩

theorem mono (s : Split A B) : Monotone s.keep := by
  intro μ ν l
  obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
  rw [s.add]
  exact le_sum _ _

theorem fixed (s : Split A B) (e : μ.carrier ≤ A) : s.keep μ = μ := by
  have h : (s.drop μ).carrier ≤ A := (carrier_mono (s.swap.le μ)).trans e
  have z := eq_zero_of_carrier
    (bot_unique ((le_inf h (s.right μ)).trans s.pair.inf_eq_bot.le))
  simpa only [z,add_zero] using s.total μ

theorem greatest (s : Split A B) (l : ν ≤ μ) (e : ν.carrier ≤ A) :
    ν ≤ s.keep μ := (s.fixed e).ge.trans (s.mono l)

def meet (s : Split A B) (t : Split C D) : Split (A ⊓ C) (B ⊔ D) where
  pair := s.pair.inf_sup t.pair
  keep μ := s.keep (t.keep μ)
  drop μ := s.drop (t.keep μ) + t.drop μ
  total μ := by rw [← add_assoc,s.total,t.total]
  left μ := le_inf (s.left _) ((carrier_mono (s.le _)).trans (t.left μ))
  right μ := by rw [carrier_add]; exact sup_le_sup (s.right _) (t.right μ)
  add μ ν := by rw [t.add,s.add]

def join (s : Split A B) (t : Split C D) : Split (A ⊔ C) (B ⊓ D) :=
  (s.swap.meet t.swap).swap

def basic (u : X) : Split (openSub u) (closedSub u) where
  pair := openSub_isCompl_closedSub u
  keep μ := ⟨_,μ.val.restrict_isFiniteValuation u (μ.ne_top u)⟩
  drop μ := ⟨μ.val.restrictClosed u,
    ⟨ne_top_of_le_ne_top (μ.ne_top ⊤) (μ.val.restrictClosed_le u _)⟩⟩
  total μ := ext fun x => (add_comm _ _).trans (μ.val.restrictClosed_add u x)
  left μ := carrier_le.mpr fun a b (e : a ⊓ u = b ⊓ u) => by
    change μ (u ⊓ a) = μ (u ⊓ b)
    rw [inf_comm u,e,inf_comm]
  right μ := carrier_le.mpr fun a b (e : a ⊔ u = b ⊔ u) => by
    change μ (u ⊔ a) - μ u = μ (u ⊔ b) - μ u
    rw [sup_comm u,e,sup_comm]
  add _ _ := ext fun _ => rfl

theorem exists_of_constructible (c : Constructible A) : ∃ B, Nonempty (Split A B) := by
  induction c with
  | opens u => exact ⟨_,⟨basic u⟩⟩
  | closed u => exact ⟨_,⟨(basic u).swap⟩⟩
  | inf _ _ p q =>
    obtain ⟨_,⟨s⟩⟩ := p
    obtain ⟨_,⟨t⟩⟩ := q
    exact ⟨_,⟨s.meet t⟩⟩
  | sup _ _ p q =>
    obtain ⟨_,⟨s⟩⟩ := p
    obtain ⟨_,⟨t⟩⟩ := q
    exact ⟨_,⟨s.join t⟩⟩

def choose (c : Constructible A) : Split A (exists_of_constructible c).choose :=
  Classical.choice (exists_of_constructible c).choose_spec

theorem compare (s : Split A B) (t : Split C D) (l : A ≤ C) (μ : FiniteLaw X) :
    s.keep μ ≤ t.keep μ :=
  t.greatest (s.le μ) ((s.left μ).trans l)

theorem unique (s : Split A B) (t : Split A C) (μ : FiniteLaw X) : s.keep μ = t.keep μ :=
  le_antisymm (s.compare t le_rfl μ) (t.compare s le_rfl μ)

end Split
end SigmaValuation.FiniteLaw
end
