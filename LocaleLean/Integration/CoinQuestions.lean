/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.QuestionCount
import LocaleLean.Integration.BranchAgreement

/-! # Even locating the original coin opens requires continuum many probes

There is a fixed continuum of strict enlargements of the original
observable family. Each is carried there by a fair-price preserving
symmetry of the lattice. Any one region law distinguishes at most
countably many of them by either its price or its zero class.
-/

namespace CantorSpace.LimitCoin
open Cardinal Filter LimitOpens LimitOpens.Independent NullPieces Observable
open SigmaSublocale (openSub)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
variable {ι : Type}

open NoAlarm
local notation "O" => Set.range (openSub (α := RandomOpens))

/-- The image of the original logic in common coordinates. -/
def copyMap {F : Filter ℕ} (f : F ≤ cofinite) (b : F.IsCountablyGenerated) : L ≃o L :=
  (copy f b).choose.symm.sublocales.trans (presentation F)

theorem copyMap_price {F : Filter ℕ} (f : F ≤ cofinite) (b : F.IsCountablyGenerated)
    (Z : L) : randomValuation.outerSub (copyMap f b Z) = randomValuation.outerSub Z := by
  apply (randomValuation.outer_agree_iff random_fitted _ random_fitted randomValuation).mpr _ Z
  intro u
  rw [copyMap,OrderIso.trans_apply,OrderIso.sublocales_open,measured f,
    SigmaValuation.outerSub_openSub]
  rw [(copy f b).choose_spec,OrderIso.apply_symm_apply]

theorem copyMap_family {F : Filter ℕ} (f : F ≤ cofinite) (b : F.IsCountablyGenerated) :
    copyMap f b '' O = opens F := by
  rw [← Set.range_comp]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨(copy f b).choose.symm x,by
      rw [Function.comp_apply,Function.comp_apply,copyMap,OrderIso.trans_apply,
        OrderIso.sublocales_open]⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,rfl⟩ := (copy f b).choose.symm.surjective u
  exact ⟨x,by rw [Function.comp_apply,Function.comp_apply,copyMap,OrderIso.trans_apply,
    OrderIso.sublocales_open]⟩

def origin := copyMap le_rfl Branch.counted

def change (a : Index) :=
  (copyMap (Branch.free a) (Branch.basis a)).trans origin.symm

def enlarged (a : Index) := change a '' O

theorem change_price (a : Index) (Z : L) :
    randomValuation.outerSub (change a Z) = randomValuation.outerSub Z := by
  have h := copyMap_price le_rfl Branch.counted (change a Z)
  change randomValuation.outerSub
    (origin (origin.symm (copyMap (Branch.free a) (Branch.basis a) Z))) = _ at h
  rw [OrderIso.apply_symm_apply,copyMap_price] at h
  exact h.symm

theorem original : origin.symm '' opens cofinite = O := by
  rw [← copyMap_family le_rfl Branch.counted,← Set.image_image]
  exact Set.ext fun Z => by simp [origin]

theorem enlarged_eq (a : Index) :
    enlarged a = origin.symm '' opens (Branch.branch a) := by
  rw [← copyMap_family (Branch.free a) (Branch.basis a),Set.image_image]
  rfl

theorem enlarged_injective : Function.Injective enlarged := by
  intro a b h
  rw [enlarged_eq,enlarged_eq] at h
  exact Branch.injective (opens_injective (Set.image_injective.mpr origin.symm.injective h))

theorem strictly_larger (a : Index) : O ⊂ enlarged a := by
  rw [enlarged_eq,← original]
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono (opens_anti (Branch.free a)),?_⟩
  exact fun h => (Branch.strict a).ne
    (opens_injective (Set.image_injective.mpr origin.symm.injective h)).symm

theorem class_change {ρ τ : SigmaValuation L} {S : Set L} :
    τ ∈ priceClass (origin.symm '' S) ρ ↔
      τ.reindex origin.symm ∈ priceClass S (ρ.reindex origin.symm) := by
  refine ⟨fun e _ m => e (Set.mem_image_of_mem _ m),?_⟩
  rintro e _ ⟨Z,m,rfl⟩
  exact e m

theorem price_exceptions (ρ : SigmaValuation L) :
    {a | priceClass O ρ ≠ priceClass (enlarged a) ρ}.Countable := by
  obtain ⟨U,c,t⟩ := Branch.exceptions random_basis (basePrice (ρ.reindex origin.symm))
  apply c.mono
  intro a h
  by_contra m
  apply h
  ext τ
  rw [enlarged_eq,← original,class_change,class_change,class_iff,class_iff]
  exact t a m _

theorem countable_exceptions (ρ : SigmaValuation L) :
    {a | priceClass O ρ ≠ priceClass (enlarged a) ρ ∨
      nullClass O ρ ≠ nullClass (enlarged a) ρ}.Countable := by
  apply ((price_exceptions ρ).union (price_exceptions (binaryPart ρ))).mono
  exact fun _ h => h.imp_right (fun k e => k (nullClass_of_binary e))

theorem many_enlargements (p : ι → SigmaValuation L) (small : #ι < 𝔠) :
    ∃ f : Index ↪ Index, ∀ a i, priceClass O (p i) = priceClass (enlarged (f a)) (p i) ∧
      nullClass O (p i) = nullClass (enlarged (f a)) (p i) := by
  obtain ⟨e⟩ := outside (small_union _ (fun i => countable_exceptions (p i)) small)
  refine ⟨⟨fun a => (e a).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun a i => ?_⟩
  exact ⟨Classical.byContradiction fun h =>
      (e a).property (Set.mem_iUnion.mpr ⟨i,Or.inl h⟩),
    Classical.byContradiction fun h => (e a).property (Set.mem_iUnion.mpr ⟨i,Or.inr h⟩)⟩

end
end CantorSpace.LimitCoin
