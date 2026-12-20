/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullBoolean
import LocaleLean.Integration.NullAtoms
import LocaleLean.Integration.ConditioningFitted
import LocaleLean.Measure.RandomQuotient

/-! # Separation by null pieces for arbitrary finite fitted laws

Passing to Ran gives a faithful space, so the Boolean obstruction applies
there even if no faithful law exists on the original σ-frame. This answers
the separation question independently of the realization of ideals.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem comap_le_open (Y : SigmaSublocale X) (B : SigmaSublocale Y.Quotient) (U : X) :
    comap Y B ≤ openSub U ↔ B ≤ openSub (Quotient.mk Y U) := by
  rw [le_open_iff_top_rel, le_open_iff_top_rel]
  rfl

theorem comap_bot_iff (Y : SigmaSublocale X) (B : SigmaSublocale Y.Quotient) :
    comap Y B = ⊥ ↔ B = ⊥ := by
  change ((comapOrderIso Y) B).val = (⊥ : Set.Iic Y).val ↔ B = ⊥
  rw [← Subtype.ext_iff, ← (comapOrderIso Y).map_bot, OrderIso.apply_eq_iff_eq]

end SigmaSublocale

namespace SigmaValuation
open SigmaSublocale Order
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Every nonempty region contains a nonempty null part. -/
def NullDetects : Prop :=
  ∀ A : SigmaSublocale X, A ≠ ⊥ → ∃ N ≤ A, N ≠ ⊥ ∧ μ.outerSub N = 0

theorem NullDetects.le {μ : SigmaValuation X} (h : NullDetects μ) (fit : IsFitted X)
    {A B : SigmaSublocale X} (pieces : ∀ N ≤ A, μ.outerSub N = 0 → N ≤ B) : A ≤ B := by
  apply fit B
  intro u le
  by_contra miss
  have ne : A ⊓ closedSub u ≠ ⊥ := fun e => miss
    ((openSub_isCompl_closedSub u).le_left_iff.mpr (disjoint_iff.mpr e))
  obtain ⟨N, sub, hn, null⟩ := h _ ne
  exact hn (bot_unique ((le_inf ((pieces N (sub.trans inf_le_left) null).trans le)
    (sub.trans inf_le_right)).trans (openSub_inf_closedSub_eq_bot u).le))

theorem NullDetects.join {μ : SigmaValuation X} (h : NullDetects μ) (fit : IsFitted X)
    (A : SigmaSublocale X) :
    SupSet.sSup {N | μ.outerSub N = 0 ∧ N ≤ A} = A :=
  le_antisymm (_root_.sSup_le fun _ ht => ht.2)
    (h.le fit fun _ le zero => _root_.le_sSup ⟨zero, le⟩)

theorem nullDetects_iff_injective (fit : IsFitted X) :
    μ.NullDetects ↔ Function.Injective (BoundedJoinIdeal.trace μ.nullPieces_lower) := by
  constructor
  · intro h A B eq
    have step {A B} (e : BoundedJoinIdeal.trace μ.nullPieces_lower A =
        BoundedJoinIdeal.trace μ.nullPieces_lower B) : A ≤ B := by
      refine h.le fit fun N le null => ?_
      let p : μ.nullPieces := ⟨N, null⟩
      exact (show p ∈ (BoundedJoinIdeal.trace μ.nullPieces_lower B).val by rw [← e]; exact le)
    exact le_antisymm (step eq) (step eq.symm)
  intro h A ne
  by_contra! bad
  apply ne
  apply h
  apply Subtype.ext
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    exact (Classical.byContradiction fun nz => bad p hp nz p.property : p.val = ⊥).le
  intro p hp
  exact (show p.val ≤ ⊥ from hp).trans bot_le

/-- The sublocale ordering and all outer masses are unchanged on
descending through a congruence on which the law is constant. -/
theorem outerSub_descend (Y : SigmaSublocale X) (good : ∀ a b, Y.rel a b → μ a = μ b)
    (B : SigmaSublocale Y.Quotient) :
    (μ.descend Y good).outerSub B = μ.outerSub (comap Y B) := by
  apply le_antisymm
  · refine _root_.le_iInf₂ fun U h => ?_
    exact (μ.descend Y good).outerSub_le_of_le ((comap_le_open Y B U).mp h)
  apply _root_.le_iInf₂
  intro a
  induction a using SigmaSublocale.Quotient.inductionOn
  rename_i u
  intro h
  exact μ.outerSub_le_of_le ((comap_le_open Y B u).mpr h)

/-- The order of the pieces lying below a given sublocale. -/
def nullBelow (Y : SigmaSublocale X) : Set (SigmaSublocale X) :=
  {A | μ.outerSub A = 0 ∧ A ≤ Y}

noncomputable def nullBelowIso (Y : SigmaSublocale X)
    (good : ∀ a b, Y.rel a b → μ a = μ b) :
    ↥(μ.descend Y good).nullPieces ≃o ↥(μ.nullBelow Y) where
  toFun N := ⟨comap Y N.val,
    (μ.outerSub_descend Y good N.val).symm.trans N.property, comap_le _ _⟩
  invFun M := ⟨pushforward M.property.2,
    (μ.outerSub_descend Y good _).trans (by rw [comap_pushforward]; exact M.property.1)⟩
  left_inv _ := Subtype.ext (pushforward_comap _ _)
  right_inv M := Subtype.ext (comap_pushforward M.property.2)
  map_rel_iff' := comap_le_comap_iff _ _ _

theorem NullDetects.descend {μ : SigmaValuation X} (h : NullDetects μ) (Y : SigmaSublocale X)
    (good : ∀ a b, Y.rel a b → μ a = μ b) : (μ.descend Y good).NullDetects := by
  intro B ne
  obtain ⟨N, le, nz, null⟩ := h (comap Y B) (mt (comap_bot_iff _ _).mp ne)
  have sub := le.trans (comap_le _ _)
  refine ⟨pushforward sub, (comap_le_comap_iff Y _ _).mp ?_, ?_, ?_⟩
  · rwa [comap_pushforward]
  · rw [Ne, ← comap_bot_iff Y, comap_pushforward]
    exact nz
  rw [μ.outerSub_descend, comap_pushforward]
  exact null

theorem nullDetects_of_cover (gen : GeneratedByCountableSubcovers (SigmaSublocale X))
    (cover : SupSet.sSup μ.nullPieces = ⊤) : μ.NullDetects :=
  by
    intro A ne
    by_contra! bad
    apply ne
    refine bot_unique (gen _ _ fun k hk le => ?_)
    obtain ⟨T, sub, ct, cov⟩ := hk μ.nullPieces (by rw [cover]; exact le_top)
    exact (Classical.byContradiction fun nz => bad k le nz
      (μ.nullPieces_lower cov (μ.nullPieces_closed T sub ct)) : k = ⊥).le

variable [IsFiniteValuation μ] (fit : IsFitted X)
include fit

theorem nullDetects_iff_ran :
    μ.NullDetects ↔ (Random.quotientValuation μ fit).NullDetects := by
  refine ⟨fun h => h.descend _ _, fun h A ne => ?_⟩
  by_cases z : μ.outerSub A = 0
  · exact ⟨A, le_rfl, ne, z⟩
  let R := Random.ran μ
  let B := pushforward (show R ⊓ A ≤ R from inf_le_left)
  have eq : comap R B = R ⊓ A := comap_pushforward _
  have bn : B ≠ ⊥ := fun e => z (by
    rw [← Random.outerSub_ran_inf μ fit, ← eq, (comap_bot_iff _ _).mpr e, μ.outerSub_bot])
  obtain ⟨N, le, nz, null⟩ := h B bn
  refine ⟨comap R N, (comap_mono R le).trans (eq.le.trans inf_le_right),
    mt (comap_bot_iff _ _).mp nz, ?_⟩
  exact (μ.outerSub_descend R (fun _ _ e => Random.measure_eq_of_ran_rel μ fit e) N).symm.trans null

/-- Exact detection criterion, with no hypothesis on the size of the base. -/
theorem nullDetects_iff_no_boolean :
    μ.NullDetects ↔ ∀ u : (Random.ran μ).Quotient, (closedSub u).IsBoolean → u = ⊤ := by
  let ν := Random.quotientValuation μ fit
  have fy := LocaleLean.Integration.Conditioning.fitted_quotient fit (Random.ran μ)
  have faith := Random.quotientValuation_faithful μ fit
  rw [μ.nullDetects_iff_ran fit, ← Random.null_join_eq_top_iff ν fy faith]
  exact ⟨fun h => top_unique (h.le fy fun _ _ null => _root_.le_sSup null),
    ν.nullDetects_of_cover faith.generated⟩

end SigmaValuation
