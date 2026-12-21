/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LocalDetection
import LocaleLean.Integration.FaithfulRegions
import LocaleLean.Integration.OutsideProbability

/-! # Detection on any interval by the absence of positive Boolean parts

The law need not be finite. After localization to a countable
finite-price cover any failure of detection contains a nonempty
Boolean sublocale on which only the empty part has price zero.
-/

open SigmaSublocale SigmaValuation Random LocaleLean.Integration

theorem SigmaSublocale.IsBoolean.comap {X : Type*} [SigmaFrame X]
    {A : SigmaSublocale X} {B : SigmaSublocale A.Quotient} (b : B.IsBoolean) :
    (A.comap B).IsBoolean := by
  intro x
  obtain ⟨y,k,l⟩ := b (SigmaSublocale.Quotient.mk A x)
  induction y using SigmaSublocale.Quotient.inductionOn
  rename_i y
  refine ⟨y,?_,?_⟩
  · rw [comap_rel,SigmaSublocale.Quotient.mk_bot,← SigmaSublocale.Quotient.mk_inf]
    exact k
  rw [comap_rel,SigmaSublocale.Quotient.mk_top,← SigmaSublocale.Quotient.mk_sup]
  exact l

namespace SigmaValuation
open Order BoundedJoinIdeal SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} {A B : SigmaSublocale X}

def NoNullPart (μ : SigmaValuation X) (A : SigmaSublocale X) : Prop :=
  ∀ B ≤ A, μ.outerSub B = 0 → B = ⊥

theorem NoNullPart.mono (h : μ.NoNullPart A) (l : B ≤ A) : μ.NoNullPart B :=
  fun _ e => h _ (e.trans l)

theorem DetectsBelow.exclude (d : μ.DetectsBelow A) (l : B ≤ A) (h : μ.NoNullPart B) :
    B = ⊥ := by
  by_contra n
  obtain ⟨N,m,k,z⟩ := d B l n
  exact k (h N m z)

section
variable [IsFiniteValuation μ] (fit : IsFitted X)
include fit

omit [IsFiniteValuation μ] in
theorem NoNullPart.restrict (h : μ.NoNullPart A) {C : SigmaSublocale A.Quotient}
    (z : (onSublocale μ fit A).outerSub C = 0) : C = ⊥ :=
  (comap_bot_iff A C).mp (h _ (comap_le _ _)
    ((onSublocale_outer μ fit A C).symm.trans z))

theorem NoNullPart.faithful (h : μ.NoNullPart A) :
    IsFaithful (onSublocale μ fit A) :=
  (faithful_iff_complemented _ (Conditioning.fitted_quotient fit A)).mpr
    (fun _ _ => h.restrict fit)

theorem NoNullPart.probability (h : μ.NoNullPart A) (n : A ≠ ⊥) :
    ∃ ν : SigmaValuation A.Quotient, IsProbabilityValuation ν ∧ IsFaithful ν := by
  let v := onSublocale μ fit A
  have p : v ⊤ ≠ 0 := by
    intro z
    have k : (⊤ : SigmaSublocale A.Quotient) = ⊥ := h.restrict fit (v.outerSub_top.trans z)
    exact n (congrArg Subtype.val
      ((comapOrderIso A).map_top.symm.trans ((congrArg (comapOrderIso A) k).trans
        (comapOrderIso A).map_bot)))
  refine ⟨v.normalize,v.normalize_probability p,fun x y e k => h.faithful fit _ _ e ?_⟩
  exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (v.measure_ne_top _))
    (ENNReal.inv_ne_top.mpr p)).mp k

theorem NoNullPart.boolean_piece (h : μ.NoNullPart A) (n : A ≠ ⊥) :
    ∃ B ≤ A, B ≠ ⊥ ∧ B.IsBoolean := by
  let v := onSublocale μ fit A
  by_contra r
  have j : SupSet.sSup v.nullPieces = ⊤ := by
    apply (null_join_eq_top_iff v (Conditioning.fitted_quotient fit A) (h.faithful fit)).mpr
    intro x g
    by_contra p
    exact r ⟨_,comap_le A (closedSub x),mt (comap_bot_iff _ _).mp
      (mt (closed_eq_bot_iff _).mp p),g.comap⟩
  have k : (⊤ : SigmaSublocale A.Quotient) ≤ ⊥ :=
    j.ge.trans (_root_.sSup_le fun _ z => (h.restrict fit z).le)
  exact n (congrArg Subtype.val ((comapOrderIso A).map_top.symm.trans
    ((congrArg (comapOrderIso A) (bot_unique k)).trans (comapOrderIso A).map_bot)))

end

theorem detectsBelow_iff_boolean (fit : IsFitted X) :
    μ.DetectsBelow A ↔ μ.FiniteOpenCover A ∧
      ∀ B ≤ A, B.IsBoolean → μ.NoNullPart B → B = ⊥ := by
  refine ⟨fun h => ⟨h.finite_cover,fun _ l _ => h.exclude l⟩,?_⟩
  rintro ⟨⟨u,f,k⟩,m⟩ B l n
  by_contra! g
  have p : μ.NoNullPart B := fun N e z => Classical.byContradiction fun a => g N e a z
  obtain ⟨ν,t,q⟩ := μ.finite_on_cover u f
  have b : ν.NoNullPart B := fun N e z => p _ e ((q N (e.trans (l.trans k))).mp z)
  obtain ⟨C,v,r,w⟩ := b.boolean_piece fit n
  exact r (m C (v.trans l) w (p.mono v))

end SigmaValuation
