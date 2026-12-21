/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservedCoordinates
import LocaleLean.Integration.ObservableMarks

/-! # Two permitted symmetries recover all the labeled tests

Use the two-sided shift and an involution with moved part equal to
one bit test. The centralizer in all order symmetries is trivial.
-/

namespace Order
variable {D E : Type*} [CompleteLattice D] [CompleteLattice E]
  {s g : D → D} {t h : E → E} {b c : ℤ → D}

def OrbitCode (s g : D → D) (b : ℤ → D) :=
  Moved g (b 0) ∧ ∀ n, s (b n) = b (n+1)

theorem OrbitCode.map (k : OrbitCode s g b) (e : D ≃o E)
    (a : ∀ x, t (e x) = e (s x)) (d : ∀ x, h (e x) = e (g x)) :
    OrbitCode t h (e ∘ b) :=
  ⟨(moved_map_iff e d).mpr k.1,fun i => (a _).trans (congrArg e (k.2 i))⟩

variable {M : Type*} [Coframe M]

theorem OrbitCode.unique {s g : M → M} {b c : ℤ → M} (k : OrbitCode s g b)
    (l : OrbitCode s g c) (inj : Function.Injective s) : b = c := by
  funext z
  induction z using Int.induction_on with
  | zero => exact k.1.unique l.1
  | succ i h => rw [← k.2,← l.2,h]
  | pred i h =>
    apply inj
    rw [k.2,l.2,sub_add_cancel,h]

def OrbitOpens (s g : D → D) : Set D :=
  {x | ∃ b, OrbitCode s g b ∧ CoordinateOpen b x}

end Order

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)

def control := flip Set.univ (bit (index 0))
def others : Set ℕ := {i | i ≠ index 0}

theorem split : IsCompl (bit (index 0)) control := bit_split _ _ (Set.mem_univ _)

theorem control_fixed : flip others control = control := by
  have c := IsCompl.of_eq
    (show flip others (bit (index 0)) ⊓ flip others control = ⊥ by
      rw [← SigmaFrameHom.map_inf,split.inf_eq_bot,SigmaFrameHom.map_bot])
    (by rw [← SigmaFrameHom.map_sup,split.sup_eq_top,SigmaFrameHom.map_top])
  rw [fixed_bit _ _ (show index 0 ∉ others from fun k => k rfl)] at c
  exact c.right_unique split

/-- Complement every other bit just when coordinate zero is positive. -/
def gate : L ≃o L := switchOn others control control_fixed

theorem gate_fair : FairMotion gate := fair_control control_fixed split

theorem gate_twice : Function.Involutive gate := twice _ _ _

theorem gate_moved : Moved gate (test 0) := by
  rw [test,openSub_eq_closedSub split]
  exact moved control_fixed ⟨index 1,fun h => one_ne_zero (index.injective h)⟩

theorem code : OrbitCode (shift 1) gate test := ⟨gate_moved,shift_test 1⟩

theorem code_unique {b : ℤ → L} (k : OrbitCode (shift 1) gate b) : b = test :=
  k.unique code (shift 1).injective

theorem centralizer (f : L ≃o L) (s : ∀ x, shift 1 (f x) = f (shift 1 x))
    (g : ∀ x, gate (f x) = f (gate x)) : f = OrderIso.refl L := by
  have h : (⇑f ∘ test) = test := code_unique (code.map f s g)
  apply bits_determine
  intro i
  obtain ⟨j,rfl⟩ := index.surjective i
  exact congrFun h j

variable {D : Type*} [CompleteLattice D] (e : L ≃o D) {s g : D → D}
  (a : ∀ x, s (e x) = e (shift 1 x)) (b : ∀ x, g (e x) = e (gate x))
include a b

theorem coordinate_recovery (u : ℤ → D) :
    OrbitCode s g u ↔ u = e ∘ test := by
  refine ⟨fun k => ?_,by rintro rfl; exact code.map e a b⟩
  have t : (⇑e.symm ∘ u) = test := code_unique (k.map e.symm
    (by intro y; obtain ⟨x,rfl⟩ := e.surjective y; rw [a,e.symm_apply_apply,e.symm_apply_apply])
    (by intro y; obtain ⟨x,rfl⟩ := e.surjective y; rw [b,e.symm_apply_apply,e.symm_apply_apply]))
  exact funext fun z => e.symm_apply_eq.mp (congrFun t z)

theorem open_recovery : OrbitOpens s g = Set.range (e ∘ openSub) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  have r : e x ∈ Set.range (e ∘ openSub) ↔ x ∈ Set.range openSub :=
    ⟨by rintro ⟨u,h⟩; exact ⟨u,e.injective h⟩,by rintro ⟨u,rfl⟩; exact ⟨u,rfl⟩⟩
  rw [r,← coordinate_iff,← coordinateOpen_map_iff e]
  simp only [OrbitOpens,Set.mem_ofPred_eq,coordinate_recovery e a b,exists_eq_left]

omit b in
theorem price_recovery (ρ : SigmaValuation D) :
    (ρ ⊤ = 1 ∧ ∀ y, ρ (s y) = ρ y) ↔ ∀ x, ρ (e x) = (μ).outerSub x := by
  constructor
  · rintro ⟨one,t⟩ x
    have k : ρ.reindex e = (μ).outerSubValuation random_fitted :=
      (shift_price (by decide : (1 : ℤ) ≠ 0)).mp ⟨(congrArg ρ e.map_top).trans one,
        fun z => (congrArg ρ (a z).symm).trans (t _)⟩
    exact congrArg (fun τ : SigmaValuation L => τ x) k
  intro k
  constructor
  · rw [← e.map_top,k,(μ).outerSub_top,IsProbabilityValuation.measure_top]
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [a,k,k]
  exact (regions_fair _).price _

end Coordinates
end CantorSpace.NullPieces
end
