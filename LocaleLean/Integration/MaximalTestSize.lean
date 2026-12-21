/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CofinalWitnesses
import LocaleLean.Integration.RareProducts

/-! # Maximal test requirements above every internally rare part

A whole upper set in the internal rare ideal has the largest possible
number of tests and the largest coinitial type. Every final segment
contains such an upper set with a copy of the powerset of the reals.
-/

open Cardinal Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X

include b in
theorem continuum_bound (fit : IsFitted X) : MeetBound 𝔠 A := by
  obtain ⟨f⟩ := open_codes b
  apply (open_iff aleph0_le_continuum fit).mp
  let S := {u : X | A ≤ openSub u}
  refine ⟨S,((mk_subtype_le _).trans (mk_le_of_injective f.injective)).trans_eq mk_set_nat,
    le_antisymm (_root_.le_iInf fun t : S => t.property) (fit _ _ ?_)⟩
  exact fun u l => _root_.iInf_le (fun t : S => openSub t.val) (⟨u,l⟩ : S)

variable (f : CutFamily Y (Set ℕ)) (l : A ≤ Y) (d : f.rest ≤ A) (t : RareAt Y A)

include t in
theorem misses_all (i) : ¬ f.piece i ≤ A :=
  fun v => (rareAt_iff_noCut (basis_regions X)).mp t
    ⟨_,⟨_,(f.test i).isCompl'⟩,v,f.nonzero i⟩

include b f l d t in
theorem relative_size (fit : IsFitted X) {κ : Cardinal} (a : ℵ₀ ≤ κ) :
    IntervalBound κ A Y ↔ 𝔠 ≤ κ := by
  refine ⟨fun k => ?_,fun w => ((continuum_bound b fit).mono w).interval l⟩
  let x : Set.Icc f.rest Y := ⟨_,d,l⟩
  have m := ((f.coordinate_bound x a).mp k).1
  have e : f.missed x.val = Set.univ := Set.eq_univ_of_forall (misses_all f t)
  rwa [e,mk_univ,mk_set_nat] at m

variable {μ : SigmaValuation X}
local notation "C" => CountableSubsets (Set ℕ)

/-- These conditions describe the two orders of tests at A and an
additional condition on the higher endpoint Y. -/
structure FullSize (μ : SigmaValuation X) (A Y : SigmaSublocale X) : Prop where
  noExact : A.NoGDeltaPart
  relative : ∀ κ : Cardinal, ℵ₀ ≤ κ → (IntervalBound κ A Y ↔ 𝔠 ≤ κ)
  exacts : ∀ κ : Cardinal, ℵ₀ ≤ κ → (SigmaGenBound κ ↥(μ.exactAbove A) ↔ 𝔠 ≤ κ)
  lower : Nonempty (TukeyPair C (↥(μ.exactAbove A))ᵒᵈ)
  upper : Nonempty (TukeyPair (↥(μ.exactAbove A))ᵒᵈ C)
  coinitiality : Order.cof (↥(μ.exactAbove A))ᵒᵈ = 𝔠

variable (h : RegularMeet ℕ Y) (r : IsRare Y) (z : μ.outerSub Y = 0)
include g b h r z

include f l d t in
theorem full_size : FullSize μ A Y := by
  have fit := Conditioning.fitted_of_clopens g
  have v := μ.nullPieces_lower l z
  have k {κ : Cardinal} (a : ℵ₀ ≤ κ) := relative_size b f l d t fit a
  have a : ℵ₀ ≤ #(Set ℕ) := aleph0_le_continuum.trans_eq mk_set_nat.symm
  have w : MeetBound (#(Set ℕ)) A := mk_set_nat.symm ▸ continuum_bound b fit
  refine ⟨no_exact g b h r l t,fun _ a => k a,?_,f.lower_type fit v d (misses_all f t),
    μ.exact_upper_type fit v a w,(f.max_cofinality fit v d (misses_all f t) a w).trans
      (CountableSubsets.cofinality_real mk_set_nat)⟩
  intro κ p
  rw [μ.exact_above_size fit v p]
  exact ⟨fun u => (k p).mp (u.interval l),fun j => (continuum_bound b fit).mono j⟩

theorem largest_above (n : Y ≠ ⊥) (m : K ≤ Y) (u : RareAt Y K) :
    ∃ (c : CutFamily Y (Set ℕ)) (F : Set (Set ℕ) ↪o {x : Set.Icc c.rest Y // RareAt Y x.val}),
      K < c.rest ∧ RareAt Y c.rest ∧
      (∀ B ∈ rareParts Y, c.rest ≤ B → FullSize μ B Y) ∧
      ∀ S, FullSize μ (F S).val.val Y := by
  obtain ⟨c,j,p,_⟩ := above g b h r n m u
  obtain ⟨F⟩ := choices g b h r c p
  exact ⟨c,F,j,p,fun _ q o => full_size g b c q.1 o q.2 h r z,
    fun S => full_size g b c (F S).val.property.2 (F S).val.property.1
      (F S).property h r z⟩


end SigmaValuation.RegularAvoidance
end
