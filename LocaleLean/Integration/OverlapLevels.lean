/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OverlapHierarchy
import LocaleLean.Integration.LowerPresentations

/-! # Intrinsic levels of the intersection hierarchy

The orders in the hierarchy are invariant under all lattice
automorphisms. As a consequence, strict inclusion gives different
abstract isomorphism types even when the input is unlabelled.
-/

open Order
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A : L} {ι : Type*}

theorem hnot_iso (e : L ≃o M) (x : L) : e (￢x) = ￢(e x) := by
  have w (y : M) : e (￢x) ≤ y ↔ ￢(e x) ≤ y := by
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [e.le_iff_le,hnot_le_iff_codisjoint_right,codisjoint_iff,
      hnot_le_iff_codisjoint_right,codisjoint_iff,← e.map_sup,← e.map_top,e.apply_eq_iff_eq]
  exact le_antisymm ((w _).mpr le_rfl) ((w _).mp le_rfl)

theorem RegularMeet.map (e : L ≃o M) (r : RegularMeet ι A) : RegularMeet ι (e A) := by
  obtain ⟨R,k,rfl⟩ := r
  exact ⟨e ∘ R,fun i => by rw [Function.comp_apply,← hnot_iso,← hnot_iso,k i],e.map_iInf R⟩

theorem withoutMeets_map (e : L ≃o M) (h : A ∈ withoutMeets ι L) :
    e A ∈ withoutMeets ι M := by
  intro B l r
  exact e.symm.injective ((h _ (e.symm_apply_le.mpr l) (r.map e.symm)).trans e.symm.map_bot.symm)

theorem withoutMeets_map_iff (e : L ≃o M) (ι : Type*) (A : L) :
    A ∈ withoutMeets ι L ↔ e A ∈ withoutMeets ι M :=
  ⟨withoutMeets_map e,fun h => by simpa only [e.symm_apply_apply] using withoutMeets_map e.symm h⟩

/-- The finite index k counts k+1 factors. The two remaining levels
exclude all finite intersections, then all countable intersections. -/
inductive OverlapLevel
  | finite (k : ℕ)
  | allFinite
  | countable

namespace OverlapLevel

def pieces (L : Type*) [Coframe L] : OverlapLevel → Set L
  | finite k => withoutMeets (Fin (k+1)) L
  | allFinite => withoutFinite L
  | countable => withoutMeets ℕ L

theorem invariant (i : OverlapLevel) (e : L ≃o M) (A : L) :
    A ∈ pieces L i ↔ e A ∈ pieces M i := by
  cases i with
  | finite k => exact withoutMeets_map_iff e _ _
  | countable => exact withoutMeets_map_iff e _ _
  | allFinite => exact forall_congr' fun _ => withoutMeets_map_iff e _ _

theorem lower (i : OverlapLevel) : IsLowerSet (pieces L i) := by
  cases i with
  | finite _ | countable => exact withoutMeets_lower _ _
  | allFinite => exact withoutFinite_lower _

theorem sub (i : OverlapLevel) : withoutMeets ℕ L ⊆ pieces L i := by
  cases i with
  | finite _ => exact withoutMeets_countable
  | allFinite => exact withoutCountable_sub
  | countable => exact Set.Subset.rfl

theorem injective (a : ∀ k, pieces L (finite (k + 1)) ⊂ pieces L (finite k))
    (d : ∀ k, pieces L allFinite ⊂ pieces L (finite k))
    (s : pieces L countable ⊂ pieces L allFinite) :
    Function.Injective (pieces L) := by
  have k : StrictAnti (fun n => pieces L (finite n)) := strictAnti_nat_of_succ_lt a
  have m (j) : pieces L countable ⊂ pieces L (finite j) := Set.ssubset_of_ssubset_of_subset
    s (d j).1
  rintro (i|_|_) (j|_|_) e
  · exact congrArg finite (k.injective e)
  · exact ((d i).ne e.symm).elim
  · exact ((m i).ne e.symm).elim
  · exact ((d j).ne e).elim
  · rfl
  · exact (s.ne e.symm).elim
  · exact ((m j).ne e).elim
  · exact (s.ne e).elim
  rfl

end OverlapLevel
end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

open Order.OverlapLevel
variable (i j : OverlapLevel)

include f g b

theorem level_closed (S : Set L) (t : S ⊆ pieces L i) (c : S.Countable) :
    SupSet.sSup S ∈ pieces L i := by
  cases i with
  | finite _ | countable => exact withoutMeets_closed f g b _ _ t c
  | allFinite =>
    exact fun n => withoutMeets_closed f g b _ _ (t.trans (withoutFinite_sub n)) c

theorem level_join : SupSet.sSup (pieces L i) = SupSet.sSup μ.nullPieces := by
  cases i with
  | finite _ | countable => exact withoutMeets_join f g b _
  | allFinite =>
    refine le_antisymm (_root_.sSup_le_sSup
      ((withoutFinite_sub 0).trans (withoutMeets_null f g _))) ?_
    exact (withoutMeets_join f g b ℕ).ge.trans (_root_.sSup_le_sSup withoutCountable_sub)

include a

theorem level_cover : ContainsCoverElements (pieces L i) :=
  .of_cover (lower i) (level_closed f g b i) ((level_join f g b i).trans
    (UpperRecovery.cover μ g a b))

def fromLevel :=
  (ContainsCoverElements.presentation b.generated (level_cover f g a b i)).ideals

theorem fromLevel_apply (A : L) (p : pieces L i) :
    p ∈ (fromLevel f g a b i A).val ↔ p.val ≤ A := Iff.rfl

def levelSymmetries : (pieces L i ≃o pieces L i) ≃ (L ≃o L) :=
  let t := ContainsCoverElements.presentation b.generated (level_cover f g a b i)
  t.isoEquiv t (by
    intro e x
    unfold t
    rw [ContainsCoverElements.part_range,ContainsCoverElements.part_range]
    exact invariant i e x)

theorem different_levels {K : L} (h : HasCountableSubcover K) (n : K ≠ ⊥) :
    Nonempty (pieces L i ≃o pieces L j) ↔ i = j := by
  let ν : FiniteLaw X := ⟨μ,inferInstance⟩
  have t : Random.IsFaithful ν.val := f
  have r := (Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f K).mp
    (small_null (μ := μ) g a b h)
  obtain ⟨U,p,_,d⟩ := FiniteLaw.Band.common_support t b r h n
  have inj : Function.Injective (pieces L) := OverlapLevel.injective
    (FiniteLaw.Band.strict_finite t g b p d n)
    (FiniteLaw.Band.strict_limit t g b p d n)
    (FiniteLaw.Band.strict_countable t g b p d n)
  refine ⟨fun e => inj (Classical.byContradiction fun q => ?_),?_⟩
  · exact ContainsCoverElements.distinct b.generated (level_cover f g a b i)
      (level_cover f g a b j) (invariant i) q e
  rintro rfl
  exact ⟨OrderIso.refl _⟩

end SigmaValuation.RegularAvoidance
end
