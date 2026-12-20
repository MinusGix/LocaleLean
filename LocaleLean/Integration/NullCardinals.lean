/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullComparison
import LocaleLean.Integration.NullSize
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-! # The exact cardinal cost of determining the observable opens

The classical additivity of the null ideal is simultaneously the
least size of an unbounded family of pieces, a cover, a family of
markings determining the opens with all masses given, and even a
family of exact null marks forcing the entire order action without
any prices. The cofinalities of the two directed orders also agree.
-/

open Cardinal Order

theorem Order.TukeyPair.cof_le {A B : Type u} [Preorder A] [Preorder B]
    (e : TukeyPair A B) : cof A ≤ cof B :=
  le_cof_iff.mpr fun _ h => (Order.cof_le (e.cofinal h)).trans mk_image_le

namespace CantorSpace.NullPieces
open NoAlarm SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "Q" => Exact

theorem null_cofinality : cof Piece = cof StreamNull :=
  le_antisymm toStreams.cof_le toPieces.cof_le

def toExact : TukeyPair Piece Q where
  forward := exactEnvelope
  backward := Subtype.val
  bounds p _ h := (le_exactEnvelope p).trans h

def ofExact : TukeyPair Q Piece where
  forward := Subtype.val
  backward := exactEnvelope
  bounds _ p h := h.trans (le_exactEnvelope p)

theorem exact_cofinality : cof Q = cof StreamNull :=
  (le_antisymm ofExact.cof_le toExact.cof_le).trans null_cofinality

theorem null_cofinality_le : cof StreamNull ≤ 𝔠 := by
  obtain ⟨e⟩ := BlockCodes.exact_size
  rw [← exact_cofinality, ← mk_set_nat, ← mk_congr e]
  exact cof_le_cardinalMk _

/-- A family is unbounded exactly when its union has nonzero outer measure. -/
theorem unbounded_iff (S : Set StreamNull) :
    ¬ BddAbove S ↔ m (⋃ A ∈ S, A.val) ≠ 0 := by
  constructor
  · exact fun h z => h ⟨⟨_, z⟩, fun A ha _ hx => Set.mem_iUnion₂.mpr ⟨A,ha,hx⟩⟩
  rintro h ⟨B,b⟩
  exact h (MeasureTheory.measure_mono_null
    (Set.iUnion₂_subset fun _ ha => b ha) B.property)

theorem stream_unbounded : ¬ BddAbove (Set.univ : Set StreamNull) := by
  rintro ⟨A,h⟩
  have all : A.val = Set.univ := Set.eq_univ_of_forall fun x =>
    h (Set.mem_univ (⟨{x},cantorMeasure_singleton x⟩ : StreamNull)) (Set.mem_singleton x)
  have z := A.property
  rw [all,MeasureTheory.measure_univ] at z
  exact one_ne_zero z

/-- Classical additivity of the fair-coin null ideal. -/
def nullAdd : Cardinal := ⨅ S : {S : Set StreamNull // ¬ BddAbove S}, #S.val

theorem nullAdd_witness : ∃ S : Set StreamNull, ¬ BddAbove S ∧ #S = nullAdd := by
  let : Nonempty {S : Set StreamNull // ¬ BddAbove S} := ⟨⟨_,stream_unbounded⟩⟩
  obtain ⟨S,h⟩ := ciInf_mem fun S : {S : Set StreamNull // ¬ BddAbove S} => #S.val
  exact ⟨S.val,S.property,h⟩

theorem nullAdd_le {S : Set StreamNull} (h : ¬ BddAbove S) : nullAdd ≤ #S :=
  ciInf_le' (ι := {S : Set StreamNull // ¬ BddAbove S}) _ ⟨S,h⟩

theorem nullAdd_le_cofinality : nullAdd ≤ cof StreamNull := by
  apply le_cof_iff.mpr
  intro S h
  apply nullAdd_le
  rintro ⟨b,ub⟩
  apply stream_unbounded
  refine ⟨b,fun x _ => ?_⟩
  obtain ⟨y,hy,le⟩ := h x
  exact le.trans (ub hy)

theorem nullAdd_le_unbounded {S : Set Piece} (h : ¬ BddAbove S) : nullAdd ≤ #S :=
  (nullAdd_le (toStreams.unbounded h)).trans mk_image_le

theorem Covers.unbounded {S : Set Piece} (h : Covers S) : ¬ BddAbove S := by
  rintro ⟨p,hp⟩
  have le : SupSet.sSup (Subtype.val '' S) ≤ p.val :=
    _root_.sSup_le (by rintro _ ⟨q,hq,rfl⟩; exact hp hq)
  exact piece_proper _ (top_unique (((covers_iff _).mp h).ge.trans le))

theorem Covers.lower_bound {S : Set Piece} (h : Covers S) : nullAdd ≤ #S :=
  nullAdd_le_unbounded h.unbounded

theorem Determines.lower_bound {S : Set Piece} (h : Determines S) : nullAdd ≤ #S :=
  h.covers.lower_bound

theorem min_cover : ∃ S : Set Piece, Covers S ∧ #S = nullAdd := by
  obtain ⟨A,unb,size⟩ := nullAdd_witness
  have h := (orbitHull_covers_iff A).mpr unb
  exact ⟨_, h, le_antisymm (mk_image_le.trans size.le) h.lower_bound⟩

theorem aleph0_lt_nullAdd : ℵ₀ < nullAdd := by
  obtain ⟨S,cov,size⟩ := min_cover
  exact lt_of_not_ge fun le =>
    countable_not_cover (Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp (size.le.trans le))) cov

/-- Fixing these marks pointwise forces the identity, with no law specified. -/
def Rigid (S : Set Piece) : Prop :=
  ∀ e : Piece ≃o Piece, (∀ p ∈ S, e p = p) → extend e = OrderIso.refl _

theorem Rigid.determines {S : Set Piece} (h : Rigid S) : Determines S := by
  intro e _ fix
  unfold family
  rw [h e fix]
  rfl

theorem Covers.enlarged {S : Set Piece} (h : Covers S) (f : Piece → Piece) (le : ∀ p, p ≤ f p) :
    Covers (f '' S) := by
  intro I sub
  exact h I fun p hp => I.property.1 (le p) (sub (Set.mem_image_of_mem f hp))

theorem bitCut_exact (p : Q) (n : ℕ) : bitCut p.val n ∈ randomValuation.exactPieces :=
  (gdelta_iff_dual_lindelof random_fitted _).mpr
    ((show IsGDelta p.val.val from p.property).dual_lindelof.sup
      (Frame.IsLindelofElem.of_isCompl_of_isLindelof
        (openSub_isCompl_closedSub (bit n)).dual isLindelof_sigmaSublocale_dual))

/-- The lower bound for determining even the unlabeled family in the
measured problem is attained by exact marks rigid in the unmeasured problem. -/
theorem min_rigid_exact :
    ∃ S : Set Piece, S ⊆ randomValuation.exactPieces ∧ Rigid S ∧ #S = nullAdd := by
  obtain ⟨S,h,size⟩ := min_cover
  let f (p : Piece) := (exactEnvelope p).val
  have large := h.enlarged f le_exactEnvelope
  let T := Set.range (fun p : S × ℕ => bitCut (f p.1.val) p.2)
  have rigid : Rigid T := by
    intro e fix
    apply large.rigid e
    rintro _ ⟨p,hp,rfl⟩ i
    exact fix _ (Set.mem_range_self ((⟨p,hp⟩,i) : S × ℕ))
  refine ⟨T, ?_, rigid, le_antisymm (mk_range_le.trans ?_) rigid.determines.lower_bound⟩
  · rintro _ ⟨⟨p,i⟩,rfl⟩
    exact bitCut_exact (exactEnvelope p.val) i
  simp only [mk_prod, lift_id, mk_nat, size, mul_aleph0_eq aleph0_lt_nullAdd.le, le_refl]

end
end CantorSpace.NullPieces
