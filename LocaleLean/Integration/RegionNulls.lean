/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierTest
import LocaleLean.Integration.NullCriterion

/-! # Reconstruction for measures given directly on regions

Here the finite σ-valuation is on the region lattice itself. It need
not come from the ordinary outer construction, nor need it preserve
filtered meets. The intrinsic countable-meet test is still exact.
The reason is that the proof uses only its complemented nulls to
select a relative interval with a faithful law.
-/

open Order Order.BoundedJoinIdeal SigmaCompleteLattice
open scoped ENNReal
namespace SigmaValuation

section General
variable {L : Type*} [Order.Coframe L] (ρ : SigmaValuation L)

def zeros := {Z | ρ Z = 0}

theorem zeros_lower : IsLowerSet ρ.zeros :=
  fun _ _ l h => bot_unique ((ρ.mono l).trans (le_of_eq h))

theorem zeros_closed : CountablyClosed ρ.zeros := by
  intro s sub ct
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rw [sSup_empty]
    exact ρ.map_bot
  obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
  change ρ (σSup f) = 0
  rw [σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono _)]
  apply bot_unique
  apply iSup_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ]
    have z : ρ (f n) = 0 := sub (Set.mem_range_self n)
    exact (ρ.map_sup _ _).trans (by rw [z,zero_add]; exact ih)

end General

variable {X : Type*} [SigmaFrame X] (ρ : SigmaValuation (SigmaSublocale X))

/-- This test uses only the partial order of the zero-price regions. -/
def ZeroTest := CountableMeetsAt (⊥ : BoundedJoinIdeal ρ.zeros)

theorem zero_test_of_iso {Y : Type*} [SigmaFrame Y]
    (e : SigmaSublocale Y ≃o BoundedJoinIdeal ρ.zeros) : ρ.ZeroTest :=
  SigmaSublocale.countableMeets_bot.map_bot e

theorem zero_trace_necessary (b : Function.Bijective (trace ρ.zeros_lower)) :
    ρ.ZeroTest ∧ sSup ρ.zeros = ⊤ := by
  have iff (A B) : trace ρ.zeros_lower A ≤ trace ρ.zeros_lower B ↔ A ≤ B := by
    refine ⟨fun l => ?_,fun le _ hp => le_trans hp le⟩
    apply inf_eq_left.mp
    apply b.1
    exact le_antisymm (fun _ hp => (show _ ≤ A ⊓ B from hp).trans inf_le_left)
      (fun p hp => show p.val ≤ A ⊓ B from le_inf hp (l hp))
  refine ⟨ρ.zero_test_of_iso (OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (trace ρ.zeros_lower) iff) b.2),top_unique ?_⟩
  exact (iff _ _).mp fun p _ => le_sSup p.property

variable [ρ.IsFiniteValuation]

/-- The carrier depends only on agreement in measure for open tests. -/
noncomputable def openLaw : FiniteLaw X :=
  ⟨ρ.onOpens,⟨by rw [onOpens_top]; exact ρ.measure_ne_top _⟩⟩

theorem carrier_le_iff {A B : SigmaSublocale X} (c : IsCompl A B) :
    ρ.openLaw.carrier ≤ A ↔ B ∈ ρ.zeros := by
  have h : ρ.onOpens = ρ.openLaw.val := rfl
  rw [← FiniteLaw.full_iff,← FiniteLaw.agree_compl h c]
  have total : ρ A + ρ B = ρ.openLaw ⊤ := by
    rw [← ρ.map_sup_of_Disjoint c.disjoint,c.sup_eq_top]
    exact ρ.onOpens_top.symm
  change _ ↔ ρ B = 0
  rw [← total]
  exact ⟨fun e => (ENNReal.add_right_inj (ρ.measure_ne_top A)).mp
    (e.symm.trans (add_zero _).symm),fun z => by rw [z,add_zero]⟩

theorem carrier_selects : OutsideCovered ρ.zeros ρ.openLaw.carrier := by
  intro A _ h
  apply complemented_separate
  rintro B ⟨D,c⟩ le
  exact h B D c ((ρ.carrier_le_iff c).mp le)

theorem carrier_generated : GeneratedByCountableSubcovers
    (SigmaSublocale ρ.openLaw.carrier.Quotient) :=
  (LocaleLean.Integration.Conditioning.Reduction.faithful ρ.openLaw.val).generated

theorem zero_test_iff_bounded :
    ρ.ZeroTest ↔ BoundedOff ρ.zeros ρ.openLaw.carrier :=
  test_iff_boundedOff ρ.zeros_lower ρ.zeros_closed ρ.carrier_selects
    (SigmaSublocale.comapOrderIso _) ρ.carrier_generated

noncomputable def zeroInterval (h : ρ.ZeroTest) :
    Set.Iic (sSup ρ.zeros) ≃o BoundedJoinIdeal ρ.zeros :=
  sublocaleInterval ρ.zeros_lower ρ.zeros_closed ρ.carrier_selects
    (SigmaSublocale.comapOrderIso _) ρ.carrier_generated h

theorem zeroInterval_apply (h : ρ.ZeroTest) (A : Set.Iic (sSup ρ.zeros)) :
    ρ.zeroInterval h A = trace ρ.zeros_lower A.val := rfl

theorem zeroInterval_symm (h : ρ.ZeroTest) (I : BoundedJoinIdeal ρ.zeros) :
    ((ρ.zeroInterval h).symm I).val = I.realize := rfl

theorem zero_test_iff_interval :
    ρ.ZeroTest ↔ Nonempty (Set.Iic (sSup ρ.zeros) ≃o BoundedJoinIdeal ρ.zeros) :=
  ⟨fun h => ⟨ρ.zeroInterval h⟩,fun ⟨e⟩ =>
    ρ.zero_test_of_iso ((SigmaSublocale.comapOrderIso _).trans e)⟩


/-- If the nulls cover, the same test suffices for the whole lattice. -/
noncomputable def zeroReconstruction (h : ρ.ZeroTest) (cover : sSup ρ.zeros = ⊤) :
    SigmaSublocale X ≃o BoundedJoinIdeal ρ.zeros :=
  let e : SigmaSublocale X ≃o Set.Iic (sSup ρ.zeros) :=
    ⟨⟨fun A => ⟨A,le_top.trans cover.ge⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  e.trans (ρ.zeroInterval h)

theorem zeroReconstruction_apply (h : ρ.ZeroTest) (cover : sSup ρ.zeros = ⊤)
    (A : SigmaSublocale X) : ρ.zeroReconstruction h cover A = trace ρ.zeros_lower A := rfl

theorem zero_trace_iff :
    Function.Bijective (trace ρ.zeros_lower) ↔ ρ.ZeroTest ∧ sSup ρ.zeros = ⊤ :=
  ⟨ρ.zero_trace_necessary,fun ⟨h,c⟩ => (ρ.zeroReconstruction h c).bijective⟩

theorem zero_iff_rare_at (h : ρ.IsCocontinuous) (A : SigmaSublocale X) :
    ρ A = 0 ↔ RareAt ρ.openLaw.carrier A := by
  have e : ρ.onOpens = ρ.openLaw.val := rfl
  have eq := (FiniteLaw.cocontinuous_iff e).mp h
  have b := (FiniteLaw.boolean_iff_valuation ρ.openLaw).mpr ⟨ρ,eq⟩
  rw [eq,b.zero_iff_rare]

/-- The carrier is the meet of all regions of full price, even when
it has less than full price itself. -/
theorem carrier_inf_full : ρ.openLaw.carrier = sInf {Z | ρ Z = ρ ⊤} := by
  have h : ρ.onOpens = ρ.openLaw.val := rfl
  have total : ρ.openLaw ⊤ = ρ ⊤ := ρ.onOpens_top
  refine le_antisymm (le_sInf fun Z e => FiniteLaw.full_iff.mp ?_)
    (complemented_separate _ _ ?_)
  · exact le_antisymm ((ρ.openLaw.price_mono le_top).trans ρ.openLaw.price_top.le)
      (total.le.trans ((show ρ Z = ρ ⊤ from e).ge.trans (FiniteLaw.extension_le h _)))
  rintro Z ⟨W,c⟩ l
  exact sInf_le (show ρ Z = ρ ⊤ from (FiniteLaw.agree_compl h c).trans
    ((FiniteLaw.full_iff.mpr l).trans total))

theorem cocontinuous_iff_least_full :
    ρ.IsCocontinuous ↔ ∃ A, ρ A = ρ ⊤ ∧ ∀ Z, ρ Z = ρ ⊤ → A ≤ Z := by
  have total : ρ.openLaw ⊤ = ρ ⊤ := ρ.onOpens_top
  rw [FiniteLaw.carrier_test (μ := ρ.openLaw) rfl,total,ρ.carrier_inf_full]
  refine ⟨fun h => ⟨_,h,fun Z e => sInf_le e⟩,?_⟩
  rintro ⟨A,e,l⟩
  exact le_antisymm (ρ.mono le_top) (e.ge.trans (ρ.mono (le_sInf fun Z h => l Z h)))

end SigmaValuation
