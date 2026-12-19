/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ProductSupport
import LocaleLean.Integration.TonelliCantor
import LocaleLean.Integration.NoAlarmConditioning
import LocaleLean.Integration.DiscreteCost

/-! # Two individually random coins need not be jointly random

Two couplings on the same pointless product have identical marginals.
Every nonempty open has positive independent probability, yet a nonempty
closed null sublocale carries a probability law of its own.
-/

open SigmaFrame SigmaFrame.Tensor SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal
namespace CantorSpace.Joint
open LocaleLean.Integration Conditioning
noncomputable section
scoped instance randomOpensDecidableEq : DecidableEq RandomOpens := Classical.typeDecidableEq _

/-- Pairs of individually random streams. -/
abbrev Square := RandomOpens ⊗σ RandomOpens

theorem fitted : SigmaSublocale.IsFitted Square :=
  fitted_of_clopens (ClopenGenerated.tensor random_clopen_cover random_clopen_cover)

/-- Toss independently. -/
def independent : SigmaValuation Square := randomValuation ⊗ᵥ randomValuation

instance : IsProbabilityValuation independent :=
  inferInstanceAs (IsProbabilityValuation (randomValuation ⊗ᵥ randomValuation))

/-- Inverse image along the map sending one random stream to two identical copies. -/
def copy : Square →σ RandomOpens := lift SigmaFrameHom.id SigmaFrameHom.id

@[simp] theorem copy_left (U : RandomOpens) : copy (inl U) = U := lift_inl _ _ _
@[simp] theorem copy_right (U : RandomOpens) : copy (inr U) = U := lift_inr _ _ _

/-- Toss once and copy. -/
def copied : SigmaValuation Square := randomValuation.map copy

instance : IsProbabilityValuation copied :=
  ⟨by rw [copied, map_apply, copy.map_top, IsProbabilityValuation.measure_top]⟩

theorem independent_rectangle (U V : RandomOpens) :
    independent (tmul U V) = randomValuation U * randomValuation V := prod_tmul _ _ _ _

theorem copied_rectangle (U V : RandomOpens) :
    copied (tmul U V) = randomValuation (U ⊓ V) := by
  rw [copied, map_apply, tmul_def, copy.map_inf, copy_left, copy_right]

theorem marginals (U : RandomOpens) :
    independent (inl U) = randomValuation U ∧ independent (inr U) = randomValuation U ∧
    copied (inl U) = randomValuation U ∧ copied (inr U) = randomValuation U := by
  have l := independent_rectangle U ⊤
  have r := independent_rectangle ⊤ U
  rw [tmul_def, SigmaFrameHom.map_top, inf_top_eq, IsProbabilityValuation.measure_top,
    mul_one] at l
  rw [tmul_def, SigmaFrameHom.map_top, top_inf_eq, IsProbabilityValuation.measure_top,
    one_mul] at r
  exact ⟨l, r, congrArg randomValuation (copy_left U), congrArg randomValuation (copy_right U)⟩

/-- The independent law sees every nonempty open. -/
theorem full_support (W : Square) (h : independent W = 0) : W = ⊥ := by
  have s : ∀ U, randomValuation U = 0 → U = ⊥ := fun U e =>
    (randomValuation_faithful ⊥ U bot_le (randomValuation.map_bot.trans e.symm)).symm
  exact prod_full_support s s W h

theorem ran_dense : IsDense (Random.ran independent) :=
  Random.ran_dense independent fitted full_support

/-- A prefix cell of one stream. -/
def cell {n : ℕ} (w : Fin n → Bool) : Clopen RandomOpens :=
  (prefixCylinder w).map randomMap

private def pairCell {n : ℕ} (w : Fin n → Bool) : Clopen Square :=
  (cell w).map inl ⊓ (cell w).map inr

/-- The two streams have a common prefix of length n. -/
def agree (n : ℕ) : Clopen Square :=
  Finset.univ.sup fun w : Fin n → Bool => pairCell w

theorem agree_eq (n : ℕ) :
    (agree n).elt = Finset.univ.sup fun w : Fin n → Bool =>
      tmul (cell w).elt (cell w).elt := by
  classical
  unfold agree
  generalize (Finset.univ : Finset (Fin n → Bool)) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact congrArg ((pairCell i).elt ⊔ ·) ih

theorem disjoint_cells {n : ℕ} {w v : Fin n → Bool} (ne : w ≠ v) :
    Disjoint (cell w).elt (cell v).elt := (prefixObservation n).disjoint ne

/-- The probability of matching n tosses under independence. -/
theorem agree_mass (n : ℕ) : independent (agree n).elt = (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  let A (w : Fin n → Bool) := tmul (cell w).elt (cell w).elt
  have d : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    apply disjoint_iff.mpr
    unfold A
    rw [tmul_inf_tmul, (disjoint_cells ne).eq_bot, tmul_bot_left]
  have add (s : Finset (Fin n → Bool)) :
      independent (s.sup A) = ∑ i ∈ s, independent (A i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hd : Disjoint (A i) (s.sup A) := by
        apply Finset.disjoint_sup_right.mpr
        intro j hj
        exact d (by rintro rfl; contradiction)
      rw [Finset.sum_insert hi, Finset.sup_insert, independent.map_sup_of_Disjoint hd, ih]
  have mass (i : Fin n → Bool) :
      independent (A i) = randomValuation (cell i).elt * (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [show A i = tmul (cell i).elt (cell i).elt from rfl, independent_rectangle]
    exact congrArg (randomValuation (cell i).elt * ·)
      ((randomValuation_map _).trans (prefix_probability i))
  rw [agree_eq, add]
  simp_rw [mass]
  have tot : (∑ i : Fin n → Bool, randomValuation (cell i).elt) = 1 :=
    ((prefixObservation n).sum_mass randomValuation).trans IsProbabilityValuation.measure_top
  rw [← Finset.sum_mul, tot, one_mul]

/-- A finite report witnesses disagreement. -/
def unequal : Square := σSup fun n => (agree n).compl

/-- The sublocale of pairs which agree at every finite stage. -/
def diagonal := SigmaSublocale.closedSub unequal

theorem copied_agrees (n : ℕ) : copy (agree n).elt = ⊤ := by
  apply top_unique
  rw [← random_prefix_top n, agree_eq]
  apply Finset.sup_le
  intro i hi
  have le := copy.monotone (Finset.le_sup (f := fun w : Fin n → Bool =>
    tmul (cell w).elt (cell w).elt) hi)
  rw [tmul_def, copy.map_inf, copy_left, copy_right, inf_idem] at le
  exact le

theorem copy_unequal : copy unequal = ⊥ := by
  rw [unequal, copy.map_σSup]
  apply densest_σSup_eq_bot.mpr
  intro n
  have e := congrArg copy (agree n).isCompl'.inf_eq_bot
  rw [copy.map_inf, copied_agrees, top_inf_eq, copy.map_bot] at e
  exact e

theorem unequal_ne_top : unequal ≠ ⊤ := by
  intro h
  exact bot_ne_top (α := RandomOpens)
    (copy_unequal.symm.trans ((congrArg copy h).trans copy.map_top))

theorem unequal_full : independent unequal = independent ⊤ := by
  apply le_antisymm (independent.le_map_top _)
  apply tsub_eq_zero_iff_le.mp
  apply le_zero_iff.mp
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 2⁻¹) (by norm_num))
  intro n
  rw [← agree_mass n, tsub_le_iff_right]
  have e : (agree n).elt ⊔ unequal = ⊤ :=
    top_unique ((agree n).isCompl'.sup_eq_top.ge.trans
      (sup_le_sup_left (le_σSup (fun k => (agree k).compl) n) _))
  exact (congrArg independent e).ge.trans (independent.map_sup _ _)

theorem independent_unfaithful : ¬ Random.IsFaithful independent :=
  fun h => unequal_ne_top (h _ _ le_top unequal_full)

theorem diagonal_null : independent.outerSub diagonal = 0 := by
  rw [diagonal, independent.outerSub_closedSub fitted, unequal_full, tsub_self]

theorem diagonal_full : copied.outerSub diagonal = 1 := by
  rw [diagonal, copied.outerSub_closedSub fitted, IsProbabilityValuation.measure_top,
    copied, map_apply, copy_unequal, randomValuation.map_bot, tsub_zero]

theorem diagonal_has_law :
    ∃ ν : SigmaValuation diagonal.Quotient, IsProbabilityValuation ν :=
  ⟨_, Random.conditional_probability copied fitted diagonal
    (by rw [diagonal_full]; exact one_ne_zero)⟩

/-- On the closed diagonal, the two coordinates give identical answers
to every prefix question. -/
theorem same_prefix {n : ℕ} (w : Fin n → Bool) :
    (agree n).elt ⊓ inl (cell w).elt = (agree n).elt ⊓ inr (cell w).elt := by
  rw [agree_eq, Finset.sup_inf_distrib_right, Finset.sup_inf_distrib_right]
  apply congrArg (Finset.univ.sup)
  funext v
  by_cases e : v = w
  · subst v
    rw [tmul_def, inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right]
  have h := (disjoint_cells e).eq_bot
  rw [tmul_def, inf_right_comm, ← SigmaFrameHom.map_inf, h, SigmaFrameHom.map_bot,
    bot_inf_eq, inf_assoc, ← SigmaFrameHom.map_inf, h, SigmaFrameHom.map_bot, inf_bot_eq]

local notation "δ" => SigmaSublocale.Quotient.mkHom diagonal

/-- The projections agree on the diagonal, including on arbitrary opens. -/
theorem same_report (U : RandomOpens) : δ (inl U) = δ (inr U) := by
  obtain ⟨C, rfl, hc⟩ := random_prefix_cover U
  rw [SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup,
    SigmaFrameHom.map_σSup]
  apply congrArg σSup
  funext i
  rcases hc i with h | ⟨n, w, h⟩
  · rw [h, show (⊥ : Clopen RandomOpens).elt = ⊥ from rfl, SigmaFrameHom.map_bot,
      SigmaFrameHom.map_bot, SigmaFrameHom.map_bot, SigmaFrameHom.map_bot]
  rw [h]
  have top : δ (agree n).elt = ⊤ := by
    rw [← (δ).map_top]
    apply SigmaSublocale.Quotient.mk_eq_mk.mpr
    change (agree n).elt ⊔ unequal = ⊤ ⊔ unequal
    rw [top_sup_eq]
    exact top_unique ((agree n).isCompl'.sup_eq_top.ge.trans
      (sup_le_sup_left (le_σSup (fun k => (agree k).compl) n) _))
  have p := congrArg δ (same_prefix w)
  rw [(δ).map_inf, (δ).map_inf, top, top_inf_eq, top_inf_eq] at p
  exact p

/-- Restriction to the diagonal is precisely substitution of the same
stream for both variables. -/
theorem diagonal_factor : δ = ((δ).comp inl).comp copy := by
  apply SigmaFrame.Tensor.hom_ext
  · intro U
    rw [SigmaFrameHom.comp_apply, copy_left, SigmaFrameHom.comp_apply]
  · intro U
    rw [SigmaFrameHom.comp_apply, copy_right, SigmaFrameHom.comp_apply, same_report]

theorem diagonal_rel (U V : Square) : diagonal.rel U V ↔ copy U = copy V := by
  constructor
  · intro h
    change U ⊔ unequal = V ⊔ unequal at h
    have e := congrArg copy h
    rwa [copy.map_sup, copy.map_sup, copy_unequal, sup_bot_eq, sup_bot_eq] at e
  · intro h
    apply SigmaSublocale.Quotient.mk_eq_mk.mp
    change δ U = δ V
    rw [diagonal_factor]
    exact congrArg ((δ).comp inl) h

/-- The diagonal is a copy of the full random coin locale. -/
def restrictCopy : diagonal.Quotient →σ RandomOpens :=
  SigmaSublocale.Quotient.descend copy fun h => (diagonal_rel _ _).mp h

theorem diagonal_iso :
    restrictCopy.comp ((δ).comp inl) = SigmaFrameHom.id ∧
    ((δ).comp inl).comp restrictCopy = SigmaFrameHom.id := by
  constructor
  · exact SigmaFrameHom.ext fun U => copy_left U
  apply SigmaFrameHom.ext
  intro A
  induction A using SigmaSublocale.Quotient.inductionOn
  rename_i U
  exact (congrArg (fun b : Square →σ diagonal.Quotient => b U) diagonal_factor).symm

/-- Copying gives the whole diagonal as its random sublocale. -/
theorem ran_copied : Random.ran copied = diagonal := by
  apply SigmaSublocale.ext
  intro U V
  rw [Random.ran_rel_iff copied fitted, diagonal_rel, copied, map_apply, map_apply, map_apply,
    copy.map_inf]
  constructor
  · rintro ⟨hu, hv⟩
    exact (randomValuation_faithful _ _ inf_le_left hu.symm).symm.trans
      (randomValuation_faithful _ _ inf_le_right hv.symm)
  intro h
  rw [h, inf_idem]
  exact ⟨rfl, rfl⟩

/-- The two random sublocales of the very same product are disjoint. -/
theorem disjoint_ran : Random.ran independent ⊓ Random.ran copied = ⊥ := by
  rw [ran_copied]
  exact bot_unique ((inf_le_inf_right _
    ((Random.ran_le_openSub_iff _ fitted _).mpr unequal_full)).trans
    (SigmaSublocale.openSub_inf_closedSub_eq_bot unequal).le)

local notation "π" => SigmaSublocale.Quotient.mkHom (Random.ran independent)

theorem joint_unequal : π unequal = ⊤ :=
  (Random.report_top_iff independent fitted _).mpr unequal_full

theorem no_copy_factor : ¬ ∃ b : (Random.ran independent).Quotient →σ RandomOpens,
    b.comp π = copy := by
  rintro ⟨b, hb⟩
  have h := copy_unequal
  rw [← hb, SigmaFrameHom.comp_apply, joint_unequal, b.map_top] at h
  exact top_ne_bot h

/-- A finite disagreement is a clopen test. -/
def mismatch (n : ℕ) := (agree n)ᶜ.map π

theorem agree_anti : Antitone fun n => (agree n).elt := by
  intro m n h
  change (agree n).elt ≤ (agree m).elt
  rw [agree_eq, agree_eq]
  refine Finset.sup_le fun w _ => ?_
  let v : Fin m → Bool := fun i => w (Fin.castLE h i)
  have le : (cell w).elt ≤ (cell v).elt := random_prefix_le h w
  refine le_trans ?_ (Finset.le_sup (f := fun t : Fin m → Bool =>
    tmul (cell t).elt (cell t).elt) (Finset.mem_univ v))
  rw [tmul_def, tmul_def]
  exact inf_le_inf (inl.monotone le) (inr.monotone le)

theorem mismatch_mono : Monotone fun n => (mismatch n).elt := by
  intro m n h
  apply (π).monotone
  exact (agree n).isCompl'.le_right_iff.mpr
    ((agree m).isCompl'.symm.disjoint.mono le_rfl (agree_anti h))

theorem mismatch_cover : σSup (fun n => (mismatch n).elt) = ⊤ :=
  ((π).map_σSup (fun n => (agree n).compl)).symm.trans joint_unequal

/-- The first prefix length witnessing disagreement is an actual natural
number on the joint random locale. Length zero can never witness it. -/
def firstDisagreement : Set ℕ →σ (Random.ran independent).Quotient :=
  Search.firstAnswer mismatch mismatch_cover

theorem firstDisagreement_eq (n : ℕ) :
    firstDisagreement {n} = (mismatch n).elt ⊓ (Search.seen mismatch n).compl :=
  Search.firstAnswer_eq mismatch mismatch_cover n

/-- Probability that it takes more than n tosses to tell the two streams apart. -/
theorem firstDisagreement_tail (n : ℕ) :
    Random.quotientValuation independent fitted (firstDisagreement (Set.Ioi n)) =
      (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [firstDisagreement, Search.firstAnswer_tail mismatch mismatch_cover mismatch_mono]
  exact agree_mass n

theorem mean_firstDisagreement :
    Search.mean (Random.quotientValuation independent fitted) firstDisagreement = 2 := by
  rw [Search.mean_eq_sum_tails]
  simp_rw [firstDisagreement_tail]
  exact ENNReal.tsum_geometric_two

end
end CantorSpace.Joint
