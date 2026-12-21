/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundarySpectra
import LocaleLean.Integration.ManyQuotientClasses

/-! # Maximally many nonisomorphic Boolean orders inside one boundary -/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
namespace Spectra

local notation "RealCode" => Set ℕ
local notation "Tags" => Set (Set ℕ)
local notation "C" => (fun A : L => ComplementedOrder (Set.Icc A ⊤))
open Cardinal

private def similar (u : BoundaryFamily T) : Setoid Tags where
  r a d := Nonempty (C (u.part a) ≃o C (u.part d))
  iseqv := ⟨fun _ => ⟨OrderIso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

theorem many (r : IsRare T) (u : BoundaryFamily T) :
    ∃ W : Tags → L, (∀ i, W i ≤ T ∧ ¬ Nonempty (ComplementedOrder L ≃o C (W i))) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (C (W i) ≃o C (W j)) := by
  have large : #RealCode < #Tags := by
    rw [Cardinal.mk_set (α := RealCode)]
    exact Cardinal.cantor _
  have small (a : Tags) : Nonempty ({d // (similar u).r d a} ↪ RealCode) := by
    obtain ⟨f⟩ := codes (RareAt.down r (u.below a))
    let g (d : {d // (similar u).r d a}) : patterns (u.part a) :=
      ⟨pattern (u.part d.val),_,RareAt.down r (u.below d.val),d.property,rfl⟩
    refine ⟨⟨fun d => f (g d),fun {c d} h => ?_⟩⟩
    have eq : pattern (u.part c.val) = pattern (u.part d.val) :=
      congrArg Subtype.val (f.injective h)
    apply Subtype.ext
    ext i
    rw [← recover u,← recover u d.val,eq]
  obtain ⟨a,k,l⟩ := (similar u).many_classes large small ∅
  have z : u.part ∅ = ⊥ := bot_unique (_root_.iSup_le fun i => i.property.elim)
  have e := OrderIso.refl ↥(Set.Icc (u.part ∅) ⊤)
  have m : u.part ∅ ∈ withoutMeets Bool L := z.symm ▸ withoutMeets_bot Bool _
  obtain ⟨y⟩ := (interval_recognition le_top e).mp ⟨_,m,⟨e⟩⟩
  refine ⟨fun i => u.part (a i),fun i => ⟨u.below _,?_⟩,l⟩
  rintro ⟨w⟩
  exact k i ⟨w.symm.trans y⟩

theorem below_boundary (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    ∃ W : Tags → L,
      (∀ i, W i ≤ R ⊓ ￢R ∧ ¬ Nonempty (ComplementedOrder L ≃o C (W i))) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (C (W i) ≃o C (W j)) :=
  many (rare_boundary R) (RegularAvoidance.boundaryFamily gen basis r n).some

end Spectra
end Separation
end CantorSpace.NullPieces
end
