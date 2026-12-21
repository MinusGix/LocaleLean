/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomProducts
import LocaleLean.Integration.RelativeContinuity
import LocaleLean.Integration.ConditioningFitted
import LocaleLean.Integration.NullDetection
import LocaleLean.Integration.UniqueZeroOne

/-! # Two ergodic laws on one random space

Let one map preserve two finite valuations, each with the zero-one law.
Suppose they have the same null opens but different random parts. The random
part of their sum is a faithful space on which the map

* is minimal: every nonempty stable sublocale is dense (`joint_dense`);
* fails the zero-one law (`joint_not_zero_one`).

So the converse of `isDense_of_zero_one` is false. The two random parts are
stable, cover the space, and overlap in a dense null sublocale. Every stable
sublocale is null, is the whole space, or contains one of the two and has the
same mass as it (`joint_cases`).

Two such laws have random parts that meet exactly when their null opens
agree (`ran_inf_ne_bot_iff`).
-/

open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice SigmaValuation Order LocaleLean.Integration
namespace Random
noncomputable section

variable {X : Type*} [SigmaFrame X]

/-- The zero-one law for the sublocales that one map sends into themselves. -/
def ZeroOne (μ : SigmaValuation X) [IsFiniteValuation μ] (f : X →σ X) : Prop :=
  ∀ Z, Z ≤ pullback f Z → μ.outerSub Z = 0 ∨ ran μ ≤ Z

/-- A map sends the random part of a law it preserves into itself. -/
theorem ran_stable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
    {f : X →σ X} (pres : ∀ u, μ (f u) = μ u) : ran μ ≤ pullback f (ran μ) :=
  _root_.sInf_le (show pullback f (ran μ) ∈ fullMeasureSet μ from
    (outerSub_pullback fit pres _).trans (ran_measure μ fit))

theorem outerSub_sumLaw (μ ν : SigmaValuation X) (Z : SigmaSublocale X) :
    (sumLaw μ ν).outerSub Z = μ.outerSub Z + ν.outerSub Z := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε pos fin => ?_
    have fμ : μ.outerSub Z ≠ ⊤ := ne_top_of_le_ne_top fin.ne le_self_add
    have fν : ν.outerSub Z ≠ ⊤ := ne_top_of_le_ne_top fin.ne le_add_self
    have half : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa using pos.ne'
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp (show μ.outerSub Z < _ from ENNReal.lt_add_right fμ half)
    obtain ⟨leU, hU⟩ := iInf_lt_iff.mp hU
    obtain ⟨V, hV⟩ := iInf_lt_iff.mp (show ν.outerSub Z < _ from ENNReal.lt_add_right fν half)
    obtain ⟨leV, hV⟩ := iInf_lt_iff.mp hV
    refine ((sumLaw μ ν).outerSub_le_of_le 
      (show Z ≤ openSub (U ⊓ V) by rw [openSub_inf]; exact le_inf leU leV)).trans ?_
    refine (add_le_add (μ.mono inf_le_left) (ν.mono inf_le_right)).trans
      ((add_le_add hU.le hV.le).trans_eq ?_)
    rw [add_add_add_comm, ENNReal.add_halves]
  · refine _root_.le_iInf₂ fun U le => ?_
    exact add_le_add (μ.outerSub_le_of_le le) (ν.outerSub_le_of_le le)

section Quotient
variable (ρ : SigmaValuation X) [IsFiniteValuation ρ] (fit : IsFitted X)
  {f : X →σ X} (pres : ∀ u, ρ (f u) = ρ u)

/-- The part of a sublocale of `X` that lies in the random space. -/
abbrev trace (Z : SigmaSublocale X) : SigmaSublocale (ran ρ).Quotient :=
  pullback (Quotient.mkHom (ran ρ)) Z

omit [IsFiniteValuation ρ] in
theorem trace_comap (Z : SigmaSublocale (ran ρ).Quotient) : trace ρ (comap (ran ρ) Z) = Z :=
  (comapOrderIso _).injective (Subtype.ext
    ((comap_pullback _ _).trans (inf_eq_left.mpr (comap_le _ _))))

omit [IsFiniteValuation ρ] in
theorem trace_ran : trace ρ (ran ρ) = ⊤ :=
  top_unique ((gc_directImage_pullback _ _ _).mp fun _ _ h => Quotient.mk_eq_mk.mpr h)

theorem outerSub_trace (Z : SigmaSublocale X) :
    (quotientValuation ρ fit).outerSub (trace ρ Z) = ρ.outerSub Z := by
  rw [(coframe_pullback _).outer _ fit (Conditioning.fitted_quotient fit _)]
  congr 1
  apply SigmaValuation.ext
  intro u
  rw [IsCoframeMap.law_apply, pullback_openSub, outerSub_openSub]
  rfl

include fit in
theorem trace_stable {Z : SigmaSublocale X} (st : Z ≤ pullback f Z) :
    trace ρ Z ≤ pullback (mapReports fit fit f pres) (trace ρ Z) := by
  refine (pullback_mono _ st).trans_eq ?_
  rw [trace, ← pullback_comp, ← pullback_comp]
  rfl

theorem comap_stable {Z : SigmaSublocale (ran ρ).Quotient}
    (st : Z ≤ pullback (mapReports fit fit f pres) Z) :
    comap (ran ρ) Z ≤ pullback f (comap (ran ρ) Z) := by
  refine (gc_directImage_pullback (Quotient.mkHom (ran ρ)) _ _).mpr (st.trans_eq ?_)
  conv_lhs => rw [← trace_comap ρ Z]
  rw [trace, ← pullback_comp, ← pullback_comp]
  rfl

end Quotient

section Two
variable {μ ν : SigmaValuation X} [IsFiniteValuation μ] [IsFiniteValuation ν] (fit : IsFitted X)
  {f : X →σ X} (pμ : ∀ u, μ (f u) = μ u) (pν : ∀ u, ν (f u) = ν u)
  (zμ : ZeroOne μ f) (zν : ZeroOne ν f)

include fit pμ pν zμ zν in
/-- Two laws with the zero-one law are equivalent or mutually singular. -/
theorem ran_null_of_ne (ne : ran μ ≠ ran ν) : μ.outerSub (ran ν) = 0 := by
  rcases zμ _ (ran_stable fit pν) with h | le
  · exact h
  rcases zν _ (ran_stable fit pμ) with h | ge
  · have z := (ran_le_iff_null ν fit μ).mp le _ h
    rw [ran_measure μ fit] at z
    exact le_zero_iff.mp ((outerSub_le_top μ _).trans z.le)
  · exact (ne (le_antisymm le ge)).elim

variable (μ ν) in
/-- The faithful space that carries both laws. -/
abbrev Joint := (ran (sumLaw μ ν)).Quotient

variable (μ ν) in
abbrev jointLaw : SigmaValuation (Joint μ ν) := quotientValuation (sumLaw μ ν) fit

/-- The map on the joint random space. -/
abbrev jointMap : Joint μ ν →σ Joint μ ν :=
  mapReports fit fit f fun u => congrArg₂ (· + ·) (pμ u) (pν u)

theorem joint_faithful : IsFaithful (jointLaw μ ν fit) :=
  quotientValuation_faithful _ fit

theorem joint_preserving (u : Joint μ ν) :
    jointLaw μ ν fit (jointMap fit pμ pν u) = jointLaw μ ν fit u :=
  mapReports_mass _ _ _ _ u

variable (μ ν) in
/-- The random part of the first law, inside the joint space. -/
abbrev first : SigmaSublocale (Joint μ ν) := trace (sumLaw μ ν) (ran μ)

variable (μ ν) in
/-- The random part of the second law, inside the joint space. -/
abbrev second : SigmaSublocale (Joint μ ν) := trace (sumLaw μ ν) (ran ν)

theorem first_stable : first μ ν ≤ pullback (jointMap fit pμ pν) (first μ ν) :=
  trace_stable _ fit _ (ran_stable fit pμ)

theorem second_stable : second μ ν ≤ pullback (jointMap fit pμ pν) (second μ ν) :=
  trace_stable _ fit _ (ran_stable fit pν)

include fit in
theorem first_sup_second : first μ ν ⊔ second μ ν = ⊤ := by
  rw [← pullback_sup, ← ran_sum μ fit ν]
  exact trace_ran _

include pμ pν zμ zν in
theorem first_mass (ne : ran μ ≠ ran ν) : (jointLaw μ ν fit).outerSub (first μ ν) = μ ⊤ := by
  rw [outerSub_trace, outerSub_sumLaw, ran_measure μ fit,
    ran_null_of_ne fit pν pμ zν zμ ne.symm, add_zero]

include pμ pν zμ zν in
theorem second_mass (ne : ran μ ≠ ran ν) : (jointLaw μ ν fit).outerSub (second μ ν) = ν ⊤ := by
  rw [outerSub_trace, outerSub_sumLaw, ran_measure ν fit,
    ran_null_of_ne fit pμ pν zμ zν ne, zero_add]

include pμ pν zμ zν in
theorem overlap_null (ne : ran μ ≠ ran ν) :
    (jointLaw μ ν fit).outerSub (first μ ν ⊓ second μ ν) = 0 := by
  have e : first μ ν ⊓ second μ ν = trace (sumLaw μ ν) (ran μ ⊓ ran ν) :=
    ((coframe_pullback _).map_inf _ _).symm
  rw [e, outerSub_trace, outerSub_sumLaw, add_eq_zero]
  exact ⟨le_zero_iff.mp ((outerSub_mono μ inf_le_right).trans
      (ran_null_of_ne fit pμ pν zμ zν ne).le),
    le_zero_iff.mp ((outerSub_mono ν inf_le_left).trans
      (ran_null_of_ne fit pν pμ zν zμ ne.symm).le)⟩

include zμ zν in
/-- **Stable sublocales of the joint space.** There are four kinds, according to
which of the two random parts they contain. The mass is determined by the kind. -/
theorem joint_cases {Z : SigmaSublocale (Joint μ ν)}
    (st : Z ≤ pullback (jointMap fit pμ pν) Z) :
    (jointLaw μ ν fit).outerSub Z = 0 ∨
    (first μ ν ≤ Z ∧ (jointLaw μ ν fit).outerSub Z = μ ⊤) ∨
    (second μ ν ≤ Z ∧ (jointLaw μ ν fit).outerSub Z = ν ⊤) ∨ Z = ⊤ := by
  let C := comap (ran (sumLaw μ ν)) Z
  have sC : C ≤ pullback f C := comap_stable _ fit _ st
  have eZ : trace (sumLaw μ ν) C = Z := trace_comap _ Z
  have mass : (jointLaw μ ν fit).outerSub Z = μ.outerSub C + ν.outerSub C := by
    rw [← eZ, outerSub_trace, outerSub_sumLaw]
  have full {κ : SigmaValuation X} [IsFiniteValuation κ] (h : ran κ ≤ C) :
      κ.outerSub C = κ ⊤ :=
    le_antisymm (outerSub_le_top κ _) ((ran_measure κ fit).ge.trans (outerSub_mono κ h))
  rcases zμ C sC with a | a <;> rcases zν C sC with b | b
  · exact Or.inl (by rw [mass, a, b, add_zero])
  · exact Or.inr (Or.inr (Or.inl ⟨(pullback_mono _ b).trans_eq eZ, by
      rw [mass, a, full b, zero_add]⟩))
  · exact Or.inr (Or.inl ⟨(pullback_mono _ a).trans_eq eZ, by
      rw [mass, b, full a, add_zero]⟩)
  · refine Or.inr (Or.inr (Or.inr (top_unique ?_)))
    rw [← first_sup_second fit]
    exact sup_le ((pullback_mono _ a).trans_eq eZ) ((pullback_mono _ b).trans_eq eZ)

/-- An open that misses the random part of a law is null for it. -/
theorem null_of_ran_le {κ : SigmaValuation X} [IsFiniteValuation κ] (fit : IsFitted X)
    {R : SigmaSublocale X} {u : X}
    (h : ran κ ≤ comap R (closedSub (SigmaSublocale.Quotient.mk R u))) : κ u = 0 := by
  refine (measure_eq_of_ran_rel κ fit (a := u) (b := ⊥) (h _ _ ?_)).trans κ.map_bot
  change SigmaSublocale.Quotient.mk R u ⊔ SigmaSublocale.Quotient.mk R u =
    SigmaSublocale.Quotient.mk R ⊥ ⊔ SigmaSublocale.Quotient.mk R u
  rw [sup_idem]
  exact (bot_sup_eq _).symm

include zμ zν in
/-- **The joint map is minimal** when the two laws have the same null opens. -/
theorem joint_dense (same : ∀ u, μ u = 0 ↔ ν u = 0) {Z : SigmaSublocale (Joint μ ν)}
    (st : Z ≤ pullback (jointMap fit pμ pν) Z) (ne : Z ≠ ⊥) : IsDense Z := by
  let T := jointMap (μ := μ) (ν := ν) fit pμ pν
  refine (covers_iff (iterates_acting T)).mp (fun W nW =>
    covers_of_trivial (iterates_acting T) (fun W sW nW => ?_) nW) Z (stable_iterates.mpr st) ne
  have sC := comap_stable _ fit _ (stable_iterates.mp (stable_closedSub.mpr sW))
  induction W using SigmaSublocale.Quotient.inductionOn
  rename_i u
  have out (hμ : μ u = 0) (hν : ν u = 0) : False :=
    nW ((quotientValuation_eq_zero_iff _ fit _).mp
      ((congrArg₂ (· + ·) hμ hν).trans (add_zero _)))
  rcases zμ _ sC with a | a
  · rcases zν _ sC with b | b
    · refine (null_iff_no_closed (jointLaw μ ν fit) (Conditioning.fitted_quotient fit _)
        (joint_faithful fit) _).mp ?_ _ le_rfl
      rw [← trace_comap _ (closedSub _), outerSub_trace, outerSub_sumLaw, a, b, add_zero]
    · have h := null_of_ran_le fit b
      exact (out ((same u).mpr h) h).elim
  · have h := null_of_ran_le fit a
    exact (out h ((same u).mp h)).elim

include fit pμ pν zμ zν in
/-- The two random parts overlap densely, although the overlap is null. -/
theorem overlap_dense (same : ∀ u, μ u = 0 ↔ ν u = 0) (pos : μ ⊤ ≠ 0) :
    IsDense (first μ ν ⊓ second μ ν) := by
  have key {κ : SigmaValuation X} [IsFiniteValuation κ] (h : κ ⊤ ≠ 0)
      (le : ∀ Z, κ.outerSub Z ≤ (sumLaw μ ν).outerSub Z) :
      trace (sumLaw μ ν) (ran κ) ≠ ⊥ := by
    intro e
    have m := outerSub_trace (sumLaw μ ν) fit (ran κ)
    rw [e, outerSub_bot] at m
    exact h ((ran_measure κ fit).ge.trans ((le _).trans m.ge) |> le_zero_iff.mp)
  have a := joint_dense fit pμ pν zμ zν same (first_stable fit pμ pν)
    (key pos fun Z => (outerSub_sumLaw μ ν Z).ge.trans' le_self_add)
  have b := joint_dense fit pμ pν zμ zν same (second_stable fit pμ pν)
    (key ((same ⊤).not.mp pos) fun Z => (outerSub_sumLaw μ ν Z).ge.trans' le_add_self)
  exact IsDense.mono (le_inf (le_densestSub a) (le_densestSub b)) densestSub_isDense

include fit pμ pν zμ zν in
/-- So the random parts of two such laws always meet, even when the laws are
mutually singular. -/
theorem ran_inf_ne_bot (same : ∀ u, μ u = 0 ↔ ν u = 0) (pos : μ ⊤ ≠ 0) :
    ran μ ⊓ ran ν ≠ ⊥ := by
  intro e
  have d := overlap_dense fit pμ pν zμ zν same pos
  have h : first μ ν ⊓ second μ ν = ⊥ := by
    rw [first, second, trace, trace, ← (coframe_pullback _).map_inf, e, pullback_bot]
  rw [h] at d
  have t : (⊤ : Joint μ ν) = ⊥ := d.eq_bot trivial
  have z := congrArg (jointLaw μ ν fit) t
  rw [SigmaValuation.map_bot] at z
  exact pos (add_eq_zero.mp (show μ ⊤ + ν ⊤ = 0 from z)).1

omit [IsFiniteValuation μ] [IsFiniteValuation ν] in
/-- Countably many null opens have a null join. -/
theorem null_σSup {κ : SigmaValuation X} (u : ℕ → X) (h : ∀ n, κ (u n) = 0) :
    κ (σSup u) = 0 := by
  let v (n : ℕ) : X := (Finset.range (n + 1)).sup u
  have fin (s : Finset ℕ) : κ (s.sup u) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, κ.map_bot]
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      exact le_zero_iff.mp ((κ.map_sup _ _).trans (by rw [h, ih, add_zero]))
  have mono : Monotone v := fun m n l =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ l))
  have le : σSup u ≤ σSup v := σSup_le _ _ fun n =>
    (Finset.le_sup (f := u) (Finset.self_mem_range_succ n)).trans (le_σSup v n)
  refine le_zero_iff.mp ((κ.mono le).trans ?_)
  rw [κ.σcontinuous mono]
  exact _root_.iSup_le fun n => (fin _).le

include fit pμ zν in
/-- If the random parts of two laws meet, an open that is null for one is null
for the other. Only the second law needs to be ergodic. -/
theorem null_of_meet (meet : ran μ ⊓ ran ν ≠ ⊥) {u : X} (h : μ u = 0) : ν u = 0 := by
  let W : X := σSup fun n => iterates f n u
  have nW : μ W = 0 := null_σSup _ fun n => by
    induction n with
    | zero => exact h
    | succ n ih => exact (pμ _).trans ih
  have sW : closedSub W ≤ pullback f (closedSub W) := by
    rw [pullback_closedSub]
    refine closedSub_anti ?_
    rw [SigmaFrameHom.map_σSup]
    exact σSup_le _ _ fun n => le_σSup (fun n => iterates f n u) (n + 1)
  have miss : ran μ ≤ closedSub W := fun a b (r : a ⊔ W = b ⊔ W) => by
    have key (c : X) : (ran μ).rel c (c ⊔ W) := (ran_rel_iff μ fit _ _).mpr <| by
      rw [inf_sup_self]
      exact ⟨rfl, le_antisymm ((μ.map_sup _ _).trans (by rw [nW, add_zero]))
        (μ.mono le_sup_left)⟩
    exact (ran μ).trans (key a) (r ▸ (ran μ).symm (key b))
  rcases zν _ sW with n | le
  · refine (meet (bot_unique ?_)).elim
    rw [outerSub_closedSub ν fit, tsub_eq_zero_iff_le] at n
    have full := (ran_le_openSub_iff ν fit W).mpr (le_antisymm (ν.le_map_top _) n)
    exact (inf_le_inf miss full).trans ((inf_comm _ _).trans_le
      (openSub_inf_closedSub_eq_bot W).le)
  · have r : (ran ν).rel ⊥ W := le _ _ (by
      change ⊥ ⊔ W = W ⊔ W
      rw [bot_sup_eq, sup_idem])
    have z : ν W = 0 := (measure_eq_of_ran_rel ν fit r).symm.trans ν.map_bot
    exact le_zero_iff.mp ((ν.mono (le_σSup (fun n => iterates f n u) 0)).trans z.le)

include fit pμ pν zμ zν in
/-- **When do two random parts meet?** For two ergodic laws, neither of them zero,
they meet exactly when the laws have the same null opens. -/
theorem ran_inf_ne_bot_iff (pos : μ ⊤ ≠ 0) :
    ran μ ⊓ ran ν ≠ ⊥ ↔ ∀ u, μ u = 0 ↔ ν u = 0 :=
  ⟨fun h _ => ⟨null_of_meet fit pμ zν h, null_of_meet fit pν zμ (by rwa [inf_comm])⟩,
    fun same => ran_inf_ne_bot fit pμ pν zμ zν same pos⟩

include pμ pν zμ zν in
/-- **The joint map does not satisfy the zero-one law.** -/
theorem joint_not_zero_one (ne : ran μ ≠ ran ν) (pos : μ ⊤ ≠ 0) (pos' : ν ⊤ ≠ 0) :
    ¬ ZeroOne (jointLaw μ ν fit) (jointMap fit pμ pν) := by
  intro law
  have m := first_mass fit pμ pν zμ zν ne
  rcases law _ (first_stable fit pμ pν) with h | h
  · exact pos (m.symm.trans h)
  · rw [(ran_eq_top_iff _ (Conditioning.fitted_quotient fit _)).mpr (joint_faithful fit)] at h
    rw [top_unique h, outerSub_top] at m
    refine pos' ?_
    have : μ ⊤ + ν ⊤ = μ ⊤ + 0 := m.trans (add_zero _).symm
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp this

end Two
end
end Random
