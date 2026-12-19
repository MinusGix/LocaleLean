/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.PresentedRel
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Field.Rat

/-! # Nonnegative extended lower reals

The generator at q asserts that the value exceeds q. Negative thresholds
always hold. Roundedness says that evidence for a strict bound can be improved
locally. There is no boundedness relation, so the value +∞ is allowed.

`LowerReals` is the presented σ-frame of opens. `LowerFunction X` is the
equivalent description of a map into this locale by its threshold opens.
-/

open SigmaCompleteLattice
namespace LocaleLean
noncomputable section
universe u v

/-- The join of the tests at all strictly larger rational levels. -/
def higher {X : Type u} [SigmaFrame X] (U : ℚ → X) (q : ℚ) : X :=
  σiSup fun r => if q < r then U r else ⊥

theorem le_higher {X : Type u} [SigmaFrame X] (U : ℚ → X) {q r : ℚ} (h : q < r) :
    U r ≤ higher U q :=
  le_σiSup_of_cond (P := fun t => q < t) U r h

theorem higher_le {X : Type u} [SigmaFrame X] {U : ℚ → X} {q : ℚ} {a : X}
    (h : ∀ r, q < r → U r ≤ a) : higher U q ≤ a :=
  σiSup_cond_le (P := fun t => q < t) U a h

theorem map_higher {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]
    (h : X →σ Y) (U : ℚ → X) (q : ℚ) :
    h (higher U q) = higher (fun r => h (U r)) q :=
  h.map_σiSup_if (fun r => q < r) U

/-- The relations on the rational generators of the lower reals. -/
inductive LowerReals.Rel : FreeσFrame ℚ → FreeσFrame ℚ → Prop
  | neg (q : ℚ) (h : q < 0) : Rel (FreeσFrame.unit q) ⊤
  | round (q : ℚ) : Rel (FreeσFrame.unit q) (higher FreeσFrame.unit q)

/-- The σ-frame of opens of [0,∞] with the lower topology. -/
abbrev LowerReals := PresentedRel ℚ LowerReals.Rel

/-- Strict threshold opens of a nonnegative extended lower-real function. -/
@[ext] structure LowerFunction (X : Type u) [SigmaFrame X] where
  above : ℚ → X
  negative : ∀ q, q < 0 → above q = ⊤
  rounded : ∀ q, above q = higher above q

namespace LowerReals

def ray (q : ℚ) : LowerReals := PresentedRel.unit q

theorem ray_neg (q : ℚ) (h : q < 0) : ray q = ⊤ :=
  PresentedRel.quot_eq_of_R (Rel.neg q h)

theorem ray_rounded (q : ℚ) : ray q = higher ray q := by
  have h : ray q = PresentedRel.quotHom (R := Rel) (higher FreeσFrame.unit q) :=
    PresentedRel.quot_eq_of_R (Rel.round q)
  rw [map_higher] at h
  exact h

end LowerReals

namespace LowerFunction
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

theorem antitone (f : LowerFunction X) : Antitone f.above := by
  intro q r h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (le_higher f.above h).trans (f.rounded q).ge

/-- A homomorphism is determined by its values on the generators. -/
def ofHom (h : LowerReals →σ X) : LowerFunction X where
  above q := h (LowerReals.ray q)
  negative q hq := by rw [LowerReals.ray_neg q hq, h.map_top]
  rounded q := (congrArg h (LowerReals.ray_rounded q)).trans (map_higher h _ q)

private theorem respects (f : LowerFunction X) {a b : FreeσFrame ℚ}
    (h : LowerReals.Rel a b) : FreeσFrame.lift f.above a = FreeσFrame.lift f.above b := by
  cases h with
  | neg q hq => rw [FreeσFrame.lift_unit, SigmaFrameHom.map_top, f.negative q hq]
  | round q =>
    simp only [map_higher, FreeσFrame.lift_unit]
    exact f.rounded q

/-- Universal property of the presentation. -/
def toHom (f : LowerFunction X) : LowerReals →σ X :=
  PresentedRel.lift f.above f.respects

@[simp] theorem toHom_ray (f : LowerFunction X) (q : ℚ) :
    f.toHom (LowerReals.ray q) = f.above q := PresentedRel.lift_unit _ f.respects q

def equivHom : LowerFunction X ≃ (LowerReals →σ X) where
  toFun := toHom
  invFun := ofHom
  left_inv f := LowerFunction.ext (funext f.toHom_ray)
  right_inv h := (PresentedRel.lift_unique _ (ofHom h).respects h (fun _ => rfl)).symm

instance : PartialOrder (LowerFunction X) :=
  PartialOrder.lift above (fun _ _ => LowerFunction.ext)

theorem le_iff {f g : LowerFunction X} : f ≤ g ↔ ∀ q, f.above q ≤ g.above q := Iff.rfl

/-- Inverse image of all tests along a map of σ-locales. -/
def pullback (h : X →σ Y) (f : LowerFunction X) : LowerFunction Y where
  above q := h (f.above q)
  negative q hq := by rw [f.negative q hq, h.map_top]
  rounded q := (congrArg h (f.rounded q)).trans (map_higher h _ q)

@[simp] theorem pullback_above (h : X →σ Y) (f : LowerFunction X) (q : ℚ) :
    (f.pullback h).above q = h (f.above q) := rfl

/-- Countable suprema exist even for families that are not increasing. -/
def supSeq (f : ℕ → LowerFunction X) : LowerFunction X where
  above q := σSup fun n => (f n).above q
  negative q hq := by simp only [fun n => (f n).negative q hq, σSup_const]
  rounded q := by
    apply le_antisymm
    · apply σSup_le
      intro n
      rw [(f n).rounded q]
      exact higher_le fun r hr => (le_σSup (fun i => (f i).above r) n).trans
        (le_higher (fun t => σSup fun i => (f i).above t) hr)
    · exact higher_le fun r hr => σSup_le_σSup fun n => (f n).antitone hr.le

@[simp] theorem supSeq_above (f : ℕ → LowerFunction X) (q : ℚ) :
    (supSeq f).above q = σSup fun n => (f n).above q := rfl

theorem le_supSeq (f : ℕ → LowerFunction X) (n : ℕ) : f n ≤ supSeq f :=
  fun q => le_σSup (fun i => (f i).above q) n

theorem supSeq_le {f : ℕ → LowerFunction X} {g : LowerFunction X}
    (h : ∀ n, f n ≤ g) : supSeq f ≤ g :=
  fun q => σSup_le _ _ fun n => h n q

theorem isLUB_supSeq (f : ℕ → LowerFunction X) : IsLUB (Set.range f) (supSeq f) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact le_supSeq f n, fun _ h => supSeq_le fun n => h ⟨n, rfl⟩⟩

@[simp] theorem pullback_supSeq (h : X →σ Y) (f : ℕ → LowerFunction X) :
    (supSeq f).pullback h = supSeq (fun n => (f n).pullback h) :=
  LowerFunction.ext (funext fun _ => h.map_σSup _)

end LowerFunction
end
end LocaleLean
