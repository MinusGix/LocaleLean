/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerPrices
import LocaleLean.Integration.SelectionWithoutFit

/-! # Strict distinctions inside the coin lattice

The sublocale implication rule always preserves the null order.
It preserves prices exactly at null parameters. The ordinal sum
instead forgets one whole layer, even though the bare null order
and the bare region lattice are still separately isomorphic to the
coin ones. Its logic has a countable basis and a faithful probability.
-/

namespace LayerRule
open SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

theorem mem_family (F : LayerRule X Y) (a : X) (b : Y) :
    (openSub a,openSub b) ∈ F.family ↔ F.holds a b := by
  constructor
  · rintro ⟨u,h⟩
    have k := F.regions.injective ((F.regions_open u).trans
      (F.regions.symm_apply_eq.mp h))
    exact F.weaken u.property (openSub_le_openSub_iff.mp (Prod.mk.inj k).1.ge)
      (openSub_le_openSub_iff.mp (Prod.mk.inj k).2.le)
  intro p
  exact ⟨⟨(a,b),p⟩,F.regions.symm_apply_eq.mpr (F.regions_open _).symm⟩

theorem through_family (R S : SigmaSublocale X) :
    (through R).family ⊆ (through S).family ↔ S ≤ R := by
  rw [← through_order]
  constructor
  · exact fun sub a b h => (mem_family _ _ _).mp (sub ((mem_family _ _ _).mpr h))
  rintro h _ ⟨u,rfl⟩
  rw [Function.comp_apply,← regions_open,OrderIso.symm_apply_apply,mem_family]
  exact h _ _ u.property

theorem countable_ordinalSum (b : SigmaFrame.HasCountableBasis X)
    (d : SigmaFrame.HasCountableBasis Y) :
    SigmaFrame.HasCountableBasis (ordinalSum X Y).Opens := by
  obtain ⟨f,h⟩ := b
  obtain ⟨g,k⟩ := d
  let F := ordinalSum X Y
  obtain ⟨j,sur⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  let seq : ℕ ⊕ ℕ → F.Opens := Sum.elim (F.above ∘ f) (F.below ∘ g)
  refine ⟨seq ∘ j,fun a u l => ?_⟩
  have m (i) (le : seq i ≤ a) : seq i ≤ u := by
    obtain ⟨n,rfl⟩ := sur i
    exact l n le
  refine ⟨?_,k _ _ fun i r => (m (.inr i) ⟨bot_le,r⟩).2⟩
  rcases a.property with zero|full
  · exact zero.le.trans bot_le
  exact h _ _ fun i r => (m (.inl i) ⟨r,full.ge⟩).1

theorem countable_through_top (b : SigmaFrame.HasCountableBasis X) :
    SigmaFrame.HasCountableBasis (through (⊤ : SigmaSublocale X)).Opens := by
  obtain ⟨f,h⟩ := b
  let F := through (⊤ : SigmaSublocale X)
  let diag (a : X) : F.Opens := ⟨(a,a),inf_le_right⟩
  obtain ⟨j,sur⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  let seq : ℕ ⊕ ℕ → F.Opens := Sum.elim (diag ∘ f) (F.below ∘ f)
  refine ⟨seq ∘ j,fun a u l => ?_⟩
  have m (i) (le : seq i ≤ a) : seq i ≤ u := by
    obtain ⟨n,rfl⟩ := sur i
    exact l n le
  have le : left a ≤ right a := openSub_le_openSub_iff.mp
    ((top_inf_eq (openSub (left a))).ge.trans a.property)
  exact ⟨h _ _ fun i r => (m (.inl i) ⟨r,r.trans le⟩).1,
    h _ _ fun i r => (m (.inr i) ⟨bot_le,r⟩).2⟩

end LayerRule

namespace CantorSpace.LayerCoin
open SigmaSublocale SigmaValuation NoAlarm NullPieces LayerRule Order Observable
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

local instance : Nontrivial L := nontrivial_of_ne _ _ alarm_split.1

def coords : L × L ≃o L := square.some.symm
abbrev chain := ordinalSum X X
variable (F : LayerRule X X)
def present : SigmaSublocale F.Opens ≃o L := F.regions.symm.trans coords
abbrev price := (μ).along random_fitted (present F)

theorem strict : Random.IsFaithful (price F) :=
  along_strict random_fitted randomValuation_faithful _

theorem atomless (Z : SigmaSublocale F.Opens) : ¬ IsAtom Z :=
  fun h => no_atoms _ (((present F).isAtom_iff Z).mpr h)

theorem same_nulls_iff :
    (∀ Z, (price F).outerSub Z = 0 ↔ (μ).outerSub (present F Z) = 0) ↔
      ∀ A, IsRare A → IsRare (F.forced A) :=
  ((μ).along_nulls_iff random_fitted randomValuation_faithful coords F.regions.symm).trans
    (F.nulls_iff μ random_fitted coords random_fitted random_fitted randomValuation_faithful)

theorem same_prices_iff :
    (∀ Z, (price F).outerSub Z = (μ).outerSub (present F Z)) ↔ IsRare (F.forced ⊤) :=
  ((μ).along_prices_iff random_fitted randomValuation_faithful coords F.regions.symm).trans
    (F.prices_iff μ random_fitted coords random_fitted random_fitted randomValuation_faithful)

theorem through_nulls (R : L) (Z) :
    (price (through R)).outerSub Z = 0 ↔ (μ).outerSub (present (through R) Z) = 0 :=
  (same_nulls_iff _).mpr (fun A h => by
    rw [through_forced random_fitted]
    exact h.mono inf_le_right) Z

theorem through_prices_iff (R : L) :
    (∀ Z, (price (through R)).outerSub Z = (μ).outerSub (present (through R) Z)) ↔
      (μ).outerSub R = 0 := by
  rw [same_prices_iff,through_forced random_fitted,inf_top_eq,
    Random.null_iff_rare _ random_fitted randomValuation_faithful]

theorem nonfitted_prices :
    ∃ R : L, ¬ IsFitted (through R).Opens ∧
      ∀ Z, (price (through R)).outerSub Z = (μ).outerSub (present (through R) Z) :=
  ⟨part ⊤,mt (through_fitted_iff random_fitted _).mp (part_ne _ top_ne_bot),
    (through_prices_iff _).mpr (part_null _)⟩

theorem nulls_without_prices :
    (∀ Z, (price (through (⊤ : L))).outerSub Z = 0 ↔
      (μ).outerSub (present (through ⊤) Z) = 0) ∧
      ¬ (price (through (⊤ : L))).ApproximateComplements := by
  refine ⟨through_nulls ⊤,?_⟩
  rw [price,← (μ).along_ordinary_iff,through_prices_iff,(μ).outerSub_top,
    IsProbabilityValuation.measure_top]
  exact one_ne_zero

theorem chain_zero (A B : L) :
    (price chain).outerSub (chain.regions (A,B)) = 0 ↔ A = ⊥ ∧ (μ).outerSub B = 0 := by
  rw [Random.null_iff_rare _ random_fitted randomValuation_faithful]
  refine (chain.zero μ random_fitted coords random_fitted random_fitted
    randomValuation_faithful A B).trans ?_
  constructor
  · rintro ⟨_,b,h⟩
    refine ⟨Classical.byContradiction fun ne => (show ¬ IsRare (⊤ : L) from IsRare.not_top) ?_,b⟩
    rwa [chain,ordinal_forced ne] at h
  rintro ⟨rfl,b⟩
  rw [forced_bot]
  exact ⟨IsRare.bot,b,IsRare.bot⟩

theorem chain_join :
    SupSet.sSup (price chain).nullPieces = chain.regions (⊥,⊤) := by
  refine le_antisymm (_root_.sSup_le ?_) ?_
  · intro Z h
    obtain ⟨⟨a,b⟩,rfl⟩ := chain.regions.surjective Z
    exact chain.regions.monotone ⟨((chain_zero a b).mp h).1.le,le_top⟩
  apply chain.regions.le_symm_apply.mp
  refine ⟨bot_le,?_⟩
  rw [← all_null_join_top]
  apply SigmaSublocale.sSup_le
  intro Z z
  exact (chain.regions.le_symm_apply.mpr (_root_.le_sSup
    (show chain.regions (⊥,Z) ∈ (price chain).nullPieces from
      (chain_zero _ _).mpr ⟨rfl,z⟩))).2

theorem chain_not_detected : ¬ (price chain).NullDetects := by
  intro det
  have k : (⊤ : SigmaSublocale chain.Opens) ≤ SupSet.sSup (price chain).nullPieces :=
    det.comparison fun _ _ z => _root_.le_sSup z
  rw [chain_join,← chain.regions.map_top,OrderIso.le_iff_le] at k
  exact top_ne_bot (bot_unique (show (⊤ : L) ≤ ⊥ from k.1))

/-- Bare null orders agree, despite the missing layer. -/
def ordinalPieces : Piece ≃o ↥(price chain).nullPieces where
  toFun p := ⟨_,(chain_zero ⊥ p.val).mpr ⟨rfl,p.property⟩⟩
  invFun p := ⟨(chain.regions.symm p.val).2, by
    obtain ⟨⟨a,b⟩,e⟩ := chain.regions.surjective p.val
    rw [← e,OrderIso.symm_apply_apply]
    exact ((chain_zero a b).mp (e.symm ▸ p.property)).2⟩
  left_inv p := Subtype.ext (congrArg Prod.snd (chain.regions.symm_apply_apply (⊥,p.val)))
  right_inv p := by
    apply Subtype.ext
    change chain.regions (⊥,(chain.regions.symm p.val).2) = p.val
    obtain ⟨⟨a,b⟩,e⟩ := chain.regions.surjective p.val
    have eq := ((chain_zero a b).mp (e.symm ▸ p.property)).1
    rw [← e,OrderIso.symm_apply_apply]
    exact congrArg chain.regions (Prod.ext eq.symm rfl)
  map_rel_iff' {a b} := chain.regions.le_iff_le.trans ⟨fun h => h.2,fun h => ⟨le_rfl,h⟩⟩

end
end CantorSpace.LayerCoin
