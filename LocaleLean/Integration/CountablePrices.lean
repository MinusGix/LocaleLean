/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CantorMeasureAlgebra
import LocaleLean.Congruence.Dense

/-! # Limits of countable price families

An old alarm of arbitrarily small probability remains dense after any
countable family of signed price requests on random Cantor space. -/

namespace CantorSpace.CountablePrices
open LocaleLean LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaSublocale SigmaCompleteLattice SigmaFrame Reals NoAlarm
open scoped LocaleIntegral ENNReal
noncomputable section

variable {X : Type*} [SigmaFrame X] {I : Type*}

private def basic (g : I → X) : List I → X
  | [] => ⊤
  | i :: l => g i ⊓ basic g l

private theorem append (g : I → X) (l m : List I) :
    basic g (l ++ m) = basic g l ⊓ basic g m := by
  induction l with
  | nil => simp [basic]
  | cons i l ih => simp [basic, ih, inf_assoc]

/-- A basis element can witness any nonzero intersection. -/
private def Based (g : I → X) (A : X) : Prop :=
  ∀ Z, A ⊓ Z ≠ ⊥ → ∃ l, basic g l ≤ A ∧ basic g l ⊓ Z ≠ ⊥

variable {g : I → X} {A B : X}

private theorem atom (i : I) : Based g (g i) := by
  intro Z h
  exact ⟨[i], by simp [basic], by simpa [basic]⟩

private theorem empty : Based g ⊥ := by
  intro Z h
  simp at h

private theorem meet (a : Based g A) (b : Based g B) : Based g (A ⊓ B) := by
  intro Z h
  rw [inf_assoc] at h
  obtain ⟨l, hl, e⟩ := a _ h
  rw [← inf_assoc, inf_comm _ B, inf_assoc] at e
  obtain ⟨m, hm, d⟩ := b _ e
  refine ⟨l ++ m, ?_, ?_⟩
  · rw [append]
    exact inf_le_inf hl hm
  rw [append, inf_comm _ (basic g m), inf_assoc]
  exact d

private theorem union (a : Based g A) (b : Based g B) : Based g (A ⊔ B) := by
  intro Z h
  by_cases ha : A ⊓ Z = ⊥
  · rw [inf_sup_right, ha, bot_sup_eq] at h
    obtain ⟨l, hl, e⟩ := b Z h
    exact ⟨l, hl.trans le_sup_right, e⟩
  obtain ⟨l, hl, e⟩ := a Z ha
  exact ⟨l, hl.trans le_sup_left, e⟩

private theorem join (f : ℕ → X) (a : ∀ n, Based g (f n)) : Based g (σSup f) := by
  intro Z h
  have : ∃ n, f n ⊓ Z ≠ ⊥ := by
    by_contra! bad
    rw [σSup_inf_eq] at h
    exact h (bot_unique (σSup_le _ _ fun i => (bad i).le))
  obtain ⟨i, hi⟩ := this
  obtain ⟨l, hl, e⟩ := a i Z hi
  exact ⟨l, hl.trans (le_σSup f i), e⟩

variable {ι : Type*} (s : ι → L¹ₗ randomValuation)
private abbrev Idx (ι : Type*) := (Σ n : ℕ, Fin n → Bool) ⊕ (ι × RealGen)
private abbrev H := Hull randomValuation random_fitted
private abbrev b := embed randomValuation random_fitted

private def generator : Idx ι → H
  | .inl w => b (randomMap (prefixCylinder w.2).elt)
  | .inr (i, p) => Conditioning.price random_fitted (s i) (gen p.1 p.2)

private theorem basis {a : H} (h : Test random_fitted s a) : Based (generator s) a := by
  classical
  induction h with
  | old U =>
    obtain ⟨C, rfl, hc⟩ := random_prefix_cover U
    rw [SigmaFrameHom.map_σSup]
    apply join
    intro i
    rcases hc i with e | ⟨n, w, e⟩
    · rw [e, show (⊥ : Clopen RandomOpens).elt = ⊥ from rfl, SigmaFrameHom.map_bot]
      exact empty
    · rw [e]
      exact atom (g := generator s) (.inl ⟨n, w⟩)
  | read i W =>
    rw [eq_σiSup_gen_le W, SigmaFrameHom.map_σiSup]
    apply join
    intro n
    split
    next p _ =>
      dsimp only
      split
      · exact atom (g := generator s) (.inr (i, p))
      · rw [SigmaFrameHom.map_bot]; exact empty
    · exact empty
  | meet _ _ x y => exact meet x y
  | union _ _ x y => exact union x y
  | join f _ ih => exact join f ih

/-- Basic reports in a countable refinement contain a countable family
witnessing every nonzero open. -/
theorem exists_basis [Countable ι] :
    ∃ D : ℕ → Space random_fitted s, ∀ A, A ≠ ⊥ → ∃ n, D n ≤ A ∧ D n ≠ ⊥ := by
  classical
  have test (l : List (Idx ι)) : Test random_fitted s (basic (generator s) l) := by
    induction l with
    | nil => exact (⊤ : Space random_fitted s).property
    | cons i l ih =>
      apply Test.meet _ ih
      cases i with
      | inl w => exact .old (randomMap (prefixCylinder w.2).elt)
      | inr j => exact .read j.1 (gen j.2.1 j.2.2)
  obtain ⟨e, hee⟩ := exists_surjective_nat (List (Idx ι))
  refine ⟨fun i => ⟨_, test (e i)⟩, fun A ha => ?_⟩
  have ne : A.val ⊓ ⊤ ≠ ⊥ := by
    rw [inf_top_eq]
    exact fun eq => ha (Subtype.ext eq)
  obtain ⟨l, le, hl⟩ := basis s A.property ⊤ ne
  rw [inf_top_eq] at hl
  obtain ⟨n, rfl⟩ := hee l
  exact ⟨n, le, fun h => hl (congrArg Subtype.val h)⟩

/-- An arbitrarily small old cylinder meets any nonzero report after any map. -/
theorem small_hit (p : RandomOpens →σ X) (A : X) (r : ℝ) (hr : 0 < r) :
    ∃ V, (randomValuation V).toReal < r ∧ (A ≠ ⊥ → A ⊓ p V ≠ ⊥) := by
  classical
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2⁻¹ : ℝ) < 1)
  let C := fun w : Fin n → Bool => randomMap (prefixCylinder w).elt
  by_cases ha : A = ⊥
  · exact ⟨⊥, by simpa using hr, fun e => (e ha).elim⟩
  have someHit : ∃ w, A ⊓ p (C w) ≠ ⊥ := by
    by_contra! bad
    have aux (t : Finset (Fin n → Bool)) : A ⊓ p (t.sup C) = ⊥ := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert w t _ ih =>
        rw [Finset.sup_insert, SigmaFrameHom.map_sup, _root_.inf_sup_left, ih, bad, bot_sup_eq]
    have e := aux Finset.univ
    rw [show Finset.univ.sup C = ⊤ from random_prefix_top n, SigmaFrameHom.map_top,
      inf_top_eq] at e
    exact ha e
  obtain ⟨w, hw⟩ := someHit
  refine ⟨C w, ?_, fun _ => hw⟩
  unfold C
  rw [randomValuation_map, prefix_probability, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simpa using hn

/-- Only a countable family contained in every nonzero report is needed.
The map need not preserve a law and the target may have none. -/
theorem small_alarm_of_basis (p : RandomOpens →σ X) (D : ℕ → X)
    (cover : ∀ A, A ≠ ⊥ → ∃ n, D n ≤ A ∧ D n ≠ ⊥) {ε : ℝ} (he : 0 < ε) :
    ∃ U, (randomValuation U).toReal < ε ∧ ∀ A, A ≠ ⊥ → A ⊓ p U ≠ ⊥ := by
  obtain ⟨U, hu, good⟩ := ObservationFiltration.small_union (μ := randomValuation) he
    (fun n V => D n ≠ ⊥ → D n ⊓ p V ≠ ⊥) (fun n => small_hit p (D n))
  refine ⟨U, hu, fun A ha h => ?_⟩
  obtain ⟨n, le, hn⟩ := cover A ha
  obtain ⟨V, hv, ok⟩ := good n
  exact ok hn (bot_unique ((inf_le_inf le (p.monotone hv)).trans h.le))

/-- For every countable choice of displays, an old alarm with arbitrarily
small probability still meets every nonzero refined report. -/
theorem small_dense_alarm [Countable ι] {ε : ℝ} (he : 0 < ε) :
    ∃ U, (randomValuation U).toReal < ε ∧
      ∀ A : Space random_fitted s, A ≠ ⊥ → A ⊓ base random_fitted s U ≠ ⊥ := by
  obtain ⟨D, h⟩ := exists_basis s
  exact small_alarm_of_basis (base random_fitted s) D h he

theorem countable_never_full [Countable ι] :
    ¬ Function.Bijective (incl random_fitted s) := by
  intro full
  obtain ⟨U, hu, hd⟩ := small_dense_alarm s zero_lt_one
  obtain ⟨A, ha⟩ := (incl_bijective_iff random_fitted s).mp full U
  have az : A = ⊥ := by
    by_contra h
    exact hd A h ha.symm.inf_eq_bot
  have eq := ha.sup_eq_top
  rw [az, sup_bot_eq] at eq
  rw [← law_base random_fitted s U, eq, law_top,
    SigmaValuation.IsProbabilityValuation.measure_top, ENNReal.toReal_one] at hu
  exact lt_irrefl _ hu

open EventLogic

/-- A bet on the silence of an old alarm can have value arbitrarily close
to one while its largest certificate in the refined reports is empty. -/
theorem high_value_no_certificate [Countable ι] {ε : ℝ} (he : 0 < ε) :
    ∃ U : RandomOpens, 1 - ε < (m (reports.map U)ᶜ).toReal ∧
      (reports.refine random_fitted s).interior (reports.map U)ᶜ = ⊥ := by
  obtain ⟨U, hu, hd⟩ := small_dense_alarm s he
  refine ⟨U, ?_, ?_⟩
  · have sum := m.map_sup_of_Disjoint (isCompl_compl (x := reports.map U)).disjoint
    rw [sup_compl_eq_top, ← reports.map.map_top, reports.mass, reports.mass,
      SigmaValuation.IsProbabilityValuation.measure_top] at sum
    have e := congrArg ENNReal.toReal sum
    rw [ENNReal.toReal_one, ENNReal.toReal_add (randomValuation.measure_ne_top _)
      (m.measure_ne_top _)] at e
    linarith
  · let p := reports.refine random_fitted s
    let V := base random_fitted s U
    have c : IsCompl (p.map V) (reports.map U)ᶜ := by
      rw [show p.map V = reports.map U from reports.refine_base random_fitted s U]
      exact isCompl_compl
    have a : IsGreatest {A : Space random_fitted s | A ⊓ V ≤ ⊥} ⊥ := by
      refine ⟨show (⊥ : Space random_fitted s) ⊓ V ≤ ⊥ from inf_le_left, ?_⟩
      intro A h
      exact (Classical.byContradiction fun ne => hd A ne (bot_unique h) : A = ⊥).le
    apply (p.interior_negation c).unique
    simpa only [SigmaFrameHom.map_bot] using
      (p.implication_iff (law_faithful _ _) V ⊥ ⊥).mp a

/-- No countable family works for all null regions. Some old null region
has a dense, nonempty inverse image even after these displays are added. -/
theorem surviving_null [Countable ι] :
    ∃ Z : SigmaSublocale RandomOpens, randomValuation.outerSub Z = 0 ∧
      IsDense (SigmaSublocale.pullback (base random_fitted s) Z) ∧
      SigmaSublocale.pullback (base random_fitted s) Z ≠ ⊥ := by
  choose U small dense using fun n : ℕ =>
    small_dense_alarm s (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  let S := Set.range (fun n => openSub (U n))
  let Z := InfSet.sInf S
  let k := base random_fitted s
  have d : IsDense (SigmaSublocale.pullback k Z) := by
    apply IsDense.mono _ densestSub_isDense
    unfold Z
    rw [SigmaSublocale.pullback_sInf]
    apply SigmaSublocale.le_sInf
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [pullback_openSub]
    apply le_densestSub
    intro a ha
    change ⊥ ⊓ k (U n) = a ⊓ k (U n) at ha
    rw [bot_inf_eq] at ha
    exact Classical.byContradiction fun ne => dense n a ne ha.symm
  refine ⟨Z, ?_, d, ?_⟩
  · by_contra bad
    have fin := ne_top_of_le_ne_top (randomValuation.measure_ne_top ⊤)
      (randomValuation.outerSub_le_top Z)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos bad fin)
    have le : Z ≤ openSub (U n) := SigmaSublocale.sInf_le (Set.mem_range_self n)
    exact (small n).not_ge (hn.le.trans
      (ENNReal.toReal_mono (randomValuation.measure_ne_top _)
        (randomValuation.outerSub_le_of_le le)))
  · intro eq
    change SigmaSublocale.pullback k Z = ⊥ at eq
    rw [eq] at d
    have e := d ⊤ trivial
    exact top_ne_bot (base_injective random_fitted s randomValuation_faithful
      (by rw [SigmaFrameHom.map_top, SigmaFrameHom.map_bot]; exact e))

end
end CantorSpace.CountablePrices
