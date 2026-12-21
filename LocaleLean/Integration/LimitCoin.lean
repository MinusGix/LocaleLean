/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitLaw
import LocaleLean.SigmaSublocale.RowFilters

/-! # Many regular presentations inside the original observable family

Identify the fully separated sum with the random coin logic once and
for all. Changing the filter thins the set of observables. Whenever
the result is fitted, the same identification of regions respects
the price of every region. The observable family recovers the filter.
-/

namespace LimitOpens
open Filter SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Comparison with the separated sum. -/
def separate (F : Filter ℕ) : SigmaSublocale (LimitOpens F X) ≃o
    SigmaSublocale (LimitOpens ⊥ X) :=
  (regions F).symm.trans (regions ⊥)

def loosen {F G : Filter ℕ} (le : G ≤ F) (a : LimitOpens F X) : LimitOpens G X :=
  ⟨a.val,fun t b h => a.property t b fun c l e => h c l (e.filter_mono le)⟩

theorem separate_open {F G : Filter ℕ} (le : G ≤ F) (a : LimitOpens F X) :
    separate F (openSub a) = separate G (openSub (loosen le a)) := by
  unfold separate
  rw [OrderIso.trans_apply,OrderIso.trans_apply,← regions_open F a,
    ← regions_open G (loosen le a),OrderIso.symm_apply_apply,OrderIso.symm_apply_apply]
  rfl

theorem separate_bot (A : SigmaSublocale (LimitOpens ⊥ X)) : separate ⊥ A = A :=
  (regions ⊥).apply_symm_apply A

theorem mk_full (x : X) (r : RowOpens X) :
    ∃ a : LimitOpens ⊥ X, tip a = x ∧ rows a = r :=
  ⟨⟨(x,r),fun _ _ h => h _ le_rfl (by simp)⟩,rfl,rfl⟩

theorem price_separate (F : Filter ℕ) (μ : SigmaValuation X) [μ.IsProbabilityValuation]
    (fit : IsFitted (LimitOpens F X)) (sep : IsFitted (LimitOpens ⊥ X)) :
    ∀ Z, (law ⊥ μ).outerSub (separate F Z) = (law F μ).outerSub Z := by
  apply ((law ⊥ μ).outer_agree_iff sep (separate F) fit (law F μ)).mpr
  intro u
  rw [separate_open (bot_le : (⊥ : Filter ℕ) ≤ F),separate_bot,SigmaValuation.outerSub_openSub]
  rfl

end LimitOpens

namespace CantorSpace.LimitCoin
open Filter SigmaValuation SigmaSublocale LocaleLean.Integration LimitOpens NullPieces NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

abbrev Logic (F : Filter ℕ) := LimitOpens F X
abbrev price (F : Filter ℕ) := LimitOpens.law F μ

theorem strict (F : Filter ℕ) : Random.IsFaithful (price F) :=
  LimitOpens.faithful F randomValuation_faithful

theorem pointfree (F : Filter ℕ) (Z : SigmaSublocale (Logic F)) : ¬ IsAtom Z :=
  no_atom_of_coin_map (diag F) Z

theorem fit_iff (F : Filter ℕ) : IsFitted (Logic F) ↔ F ≤ cofinite :=
  LimitOpens.fitted_iff randomValuation_faithful random_clopen_cover

theorem regular_iff (F : Filter ℕ) : IsRegularσFrame (Logic F) ↔ F ≤ cofinite :=
  LimitOpens.regular_iff randomValuation_faithful random_clopen_cover

theorem counted (F : Filter ℕ) : SigmaFrame.HasCountableBasis (Logic F) ↔
    F.IsCountablyGenerated := LimitOpens.basis_iff random_basis F

/-- Measured classification in the countable case. -/
theorem copy {F : Filter ℕ} (free : F ≤ cofinite) (ct : F.IsCountablyGenerated) :
    ∃ e : Logic F ≃o X, ∀ a, price F a = μ (e a) :=
  ClopenCuts.classification (strict F) randomValuation_faithful
    (by rw [IsProbabilityValuation.measure_top,IsProbabilityValuation.measure_top])
    (pointfree F) no_atoms ((counted F).mpr ct) random_basis
    (LimitOpens.generated randomValuation_faithful random_clopen_cover free) random_clopen_cover

def splitLogic : Logic ⊥ ≃o X := (copy bot_le inferInstance).choose

theorem split_mass (A : SigmaSublocale (Logic ⊥)) :
    (μ).outerSub (splitLogic.sublocales A) = (price ⊥).outerSub A := by
  apply ((μ).outer_agree_iff random_fitted _ ((fit_iff _).mpr bot_le) _).mpr _ A
  intro a
  rw [OrderIso.sublocales_open,(μ).outerSub_openSub]
  exact ((copy bot_le inferInstance).choose_spec a).symm

/-- The fixed identification uses no information about F beyond
the order isomorphism splitting off its rows. -/
def presentation (F : Filter ℕ) : SigmaSublocale (Logic F) ≃o L :=
  (separate F).trans splitLogic.sublocales

theorem measured {F : Filter ℕ} (free : F ≤ cofinite) (Z : SigmaSublocale (Logic F)) :
    (μ).outerSub (presentation F Z) = (price F).outerSub Z :=
  (split_mass _).trans (price_separate F μ ((fit_iff _).mpr free) ((fit_iff _).mpr bot_le) Z)

theorem same_null_order {F : Filter ℕ} (free : F ≤ cofinite) :
    Nonempty (↥(price F).nullPieces ≃o Piece) :=
  ⟨Random.nullOrderIso _ _ ((fit_iff _).mpr free) random_fitted (presentation F)
    (by rw [(Random.ran_eq_top_iff _ ((fit_iff _).mpr free)).mpr (strict F),
      OrderIso.map_top,(Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful])⟩

theorem copy_iff (F : Filter ℕ) :
    Nonempty (X ≃o Logic F) ↔ F.IsCountablyGenerated ∧ F ≤ cofinite := by
  rw [logic_iff (presentation F),counted,regular_iff]

/-- A subfamily of the actual observable opens. -/
def opens (F : Filter ℕ) : Set L := Set.range (presentation F ∘ openSub)

theorem opens_anti : Antitone opens := by
  intro F G le _ h
  obtain ⟨a,rfl⟩ := h
  exact ⟨loosen le a,congrArg splitLogic.sublocales (separate_open le a).symm⟩

theorem opens_bot : opens ⊥ = Set.range openSub := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨splitLogic a,by
      rw [Function.comp_apply,presentation,OrderIso.trans_apply,separate_bot,
        OrderIso.sublocales_open]⟩
  rintro ⟨a,rfl⟩
  exact ⟨splitLogic.symm a,by
    rw [Function.comp_apply,presentation,OrderIso.trans_apply,separate_bot,
      OrderIso.sublocales_open,OrderIso.apply_symm_apply]⟩

def pattern (S : Set ℕ) : L :=
  splitLogic.sublocales (regions ⊥ (openSub ⊤,openSub (mask S ⊤)))

private theorem inj {Y : Type*} [SigmaFrame Y] {u v : Y} (e : openSub u = openSub v) : u = v :=
  le_antisymm (openSub_le_openSub_iff.mp e.le) (openSub_le_openSub_iff.mp e.ge)

theorem read (F : Filter ℕ) (S : Set ℕ) : pattern S ∈ opens F ↔ S ∈ F := by
  rw [← LimitOpens.read («X» := X) F S]
  constructor
  · rintro ⟨a,e⟩
    have h := (regions («X» := X) ⊥).injective (splitLogic.sublocales.injective e)
    change (regions F).symm (openSub a) = _ at h
    rw [← regions_open F a,OrderIso.symm_apply_apply] at h
    exact ⟨a,inj (Prod.mk.inj h).1,inj (Prod.mk.inj h).2⟩
  rintro ⟨a,t,r⟩
  refine ⟨a,?_⟩
  rw [Function.comp_apply,presentation,OrderIso.trans_apply,separate,OrderIso.trans_apply,
    ← regions_open F a,OrderIso.symm_apply_apply,t,r]
  rfl

theorem opens_le_iff (F G : Filter ℕ) : opens F ⊆ opens G ↔ G ≤ F :=
  ⟨fun h S mem => (read G S).mp (h ((read F S).mpr mem)),fun h => opens_anti h⟩

theorem opens_injective : Function.Injective opens :=
  fun _ _ eq => le_antisymm ((opens_le_iff _ _).mp eq.ge) ((opens_le_iff _ _).mp eq.le)

theorem proper {F : Filter ℕ} (nz : F.NeBot) : opens F ⊂ Set.range openSub := by
  rw [← opens_bot]
  exact Set.ssubset_iff_subset_ne.mpr ⟨opens_anti bot_le,fun e => nz.ne (opens_injective e)⟩

end
end CantorSpace.LimitCoin
