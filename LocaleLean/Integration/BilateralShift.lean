/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InvariantOrbit

/-! # A single symmetry determining the fair probability

Index the bits by the integers. Invariance under any nonzero power
of the shift suffices, even for a probability on the full lattice.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

namespace Coordinates
local notation "Ω" => (ℕ → Bool)

abbrev index : ℤ ≃ ℕ := Equiv.intEquivNat

def translate (z : ℤ) : Equiv.Perm ℕ :=
  index.symm.trans ((Equiv.addRight z).trans index)

theorem translate_apply (z : ℤ) (i : ℕ) : translate z i = index (index.symm i + z) := rfl

theorem translate_index (z i : ℤ) : translate z (index i) = index (i + z) := by
  rw [translate_apply,index.symm_apply_apply]

theorem translate_add (z t : ℤ) : (translate z).trans (translate t) = translate (z + t) := by
  ext i
  rw [Equiv.trans_apply,translate_apply z,translate_index,translate_apply,add_assoc]

theorem translate_zero : translate 0 = Equiv.refl ℕ := by
  ext i
  rw [translate_apply,add_zero,index.apply_symm_apply,Equiv.refl_apply]

def shift (z : ℤ) : L ≃o L := regions (translate z)

def test (i : ℤ) : L := openSub (bit (index i))

theorem shift_test (z i : ℤ) : shift z (test i) = test (i + z) := by
  rw [shift,test,regions_open,perm_bit,translate_index]
  rfl

theorem shift_law {ν : SigmaValuation X} (p : IsProbabilityValuation ν) {z : ℤ} (nz : z ≠ 0)
    (m : ∀ u, ν (perm (translate z) u) = ν u) : ν = randomValuation := by
  have e (k : ℕ) (u : X) : ν (perm (translate (k*z)) u) = ν u := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_mul,translate_zero,perm_refl]
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,← translate_add,← perm_comp,m,ih]
  apply mobile_fair IsProbabilityValuation.measure_top
  intro i n
  have inf : (Set.range (fun k : ℕ => translate (k*z) i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b eq
    have h := add_left_cancel (index.injective eq)
    exact_mod_cast mul_right_cancel₀ nz h
  obtain ⟨_,⟨k,rfl⟩,h⟩ := inf.exists_gt n
  exact ⟨_,h.le,e k⟩

theorem shift_price {ρ : SigmaValuation L} {z : ℤ} (nz : z ≠ 0) :
    (ρ ⊤ = 1 ∧ ∀ A, ρ (shift z A) = ρ A) ↔ ρ = randomValuation.outerSubValuation random_fitted := by
  constructor
  · rintro ⟨p,r⟩
    have e : ρ.onOpens = randomValuation := by
      apply shift_law ⟨ρ.onOpens_top.trans p⟩ nz
      intro x
      exact (congrArg ρ (regions_open (translate z) x).symm).trans (r _)
    exact FiniteLaw.faithful_unique (μ := ⟨randomValuation,inferInstance⟩)
      randomValuation_faithful e (SigmaValuation.ext (fun u => randomValuation.outerSub_openSub u))
  rintro rfl
  exact ⟨randomValuation.outerSub_top.trans IsProbabilityValuation.measure_top,
    (regions_fair _).price⟩

end Coordinates
end CantorSpace.NullPieces
end
