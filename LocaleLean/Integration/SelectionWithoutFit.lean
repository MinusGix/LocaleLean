/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullDifferences

/-! # The exact countable-meet criterion without fittedness

Only the zero-price case of the open difference formula is required.
Select inside the null core cut down to a σ-finite open. This works
even when the law is infinite elsewhere.
-/

namespace SigmaValuation
open SigmaSublocale Order BoundedJoinIdeal SigmaCompleteLattice
open scoped ENNReal
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

theorem weightedRestrictions_eq {u : ℕ → X} {w : ℕ → ℝ≥0∞}
    (pos : ∀ i, w i ≠ 0) (sum : (∑' i, w i) ≠ ⊤)
    [cost : IsFiniteValuation (μ.weightedRestrictions u w)]
    {a b : X} (le : a ≤ b)
    (eq : μ.weightedRestrictions u w a = μ.weightedRestrictions u w b) (i : ℕ) :
    μ (a ⊓ u i) = μ (b ⊓ u i) := by
  by_contra ne
  have lt := lt_of_le_of_ne (μ.mono (inf_le_inf_right (u i) le)) ne
  have step : ∀ j, w j * μ (a ⊓ u j) ≤ w j * μ (b ⊓ u j) :=
    fun j => mul_le_mul_right (μ.mono (inf_le_inf_right _ le)) _
  have fin : w i ≠ ⊤ := ne_top_of_le_ne_top sum (le_tsum w i)
  have strict : w i * μ (a ⊓ u i) < w i * μ (b ⊓ u i) := by
    rw [mul_comm (w i),mul_comm (w i)]
    exact ENNReal.mul_lt_mul_left (pos i) fin lt
  exact (ENNReal.tsum_lt_tsum ((μ.weightedRestrictions u w).measure_ne_top a)
    step strict).ne eq

theorem NullDetects.comparison (d : μ.NullDetects) {A B : SigmaSublocale X}
    (incl : ∀ p ≤ A, μ.outerSub p = 0 → p ≤ B) : A ≤ B := by
  apply complemented_separate
  rintro v ⟨w,c⟩ le
  apply c.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra nz
  obtain ⟨p,sub,ne,z⟩ := d _ nz
  exact ne (bot_unique ((le_inf ((incl p (sub.trans inf_le_left) z).trans le)
    (sub.trans inf_le_right)).trans c.inf_eq_bot.le))

theorem detects_iff_trace (μ : SigmaValuation X) :
    μ.NullDetects ↔ Function.Injective (trace μ.nullPieces_lower) := by
  constructor
  · intro d A B eq
    have step {A B} (le : trace μ.nullPieces_lower A ≤ trace μ.nullPieces_lower B) : A ≤ B :=
      d.comparison fun p hp z => le (show (⟨p,z⟩ : μ.nullPieces) ∈
        (trace μ.nullPieces_lower A).val from hp)
    exact le_antisymm (step eq.le) (step eq.ge)
  intro inj A nz
  by_contra! miss
  apply nz
  apply inj
  apply Subtype.ext
  refine Set.Subset.antisymm ?_ ?_
  · intro p le
    exact (Classical.byContradiction fun ne => miss p le ne p.property : p.val = ⊥).le
  intro p le
  exact (show p.val ≤ ⊥ from le).trans bot_le

namespace NullDifferences
variable (h : μ.NullDifferences)
include h

/-- A faithful finite law on the part of the core inside any
countable union of finite-price opens. -/
theorem selecting_law (u : ℕ → X) (fin : ∀ i, μ (u i) ≠ ⊤) :
    ∃ ν : SigmaValuation (μ.nullCore ⊓ openSub (σSup u)).Quotient,
      ν.IsFiniteValuation ∧ Random.IsFaithful ν := by
  obtain ⟨w,pos,sum,cost⟩ := μ.finite_weights u fin
  let ρ := μ.weightedRestrictions u w
  let R := μ.nullCore ⊓ openSub (σSup u)
  have good (a b : X) (eq : R.rel a b) : ρ a = ρ b := by
    apply tsum_congr
    intro i
    have le : μ.nullCore ⊓ openSub (u i) ≤ R :=
      inf_le_inf_left _ (openSub_mono (le_σSup u i))
    exact congrArg (w i * ·) (μ.nullCore_preserves _ _
      ((openSub_inf_rel' _ _ _ _).mp (le a b eq)))
  have reflect {a b : X} (le : a ≤ b) (eq : ρ a = ρ b) : R.rel a b := by
    unfold R
    rw [inf_openSub_σSup]
    intro i
    rw [openSub_inf_rel']
    have k := weightedRestrictions_eq pos sum le eq i
    exact Quotient.mk_eq_mk.mp ((μ.nullDifferences_iff.mp h) _ _
      ((Quotient.mkHom μ.nullCore).monotone (inf_le_inf_right (u i) le))
      (ne_top_of_le_ne_top (fin i) (μ.mono inf_le_right)) k)
  refine ⟨ρ.descend R good,⟨ρ.measure_ne_top _⟩,?_⟩
  intro a b
  refine _root_.Quotient.inductionOn₂ a b ?_
  intro x y le eq
  have part := Quotient.mk_le_mk.mp le
  exact Quotient.mk_eq_mk.mpr (R.trans (R.symm part)
    (reflect inf_le_right ((good _ _ part).trans eq)))

theorem generated_on (u : ℕ → X) (fin : ∀ i, μ (u i) ≠ ⊤) :
    GeneratedByCountableSubcovers
      (SigmaSublocale (μ.nullCore ⊓ openSub (σSup u)).Quotient) := by
  obtain ⟨_,_,faith⟩ := h.selecting_law u fin
  exact faith.generated

theorem generated [μ.IsSigmaFiniteValuation] :
    GeneratedByCountableSubcovers (SigmaSublocale μ.nullCore.Quotient) := by
  obtain ⟨u,_,cover,fin⟩ := IsSigmaFiniteValuation.exists_cover (μ := μ)
  have gen := h.generated_on u fin
  rwa [cover,openSub_top,inf_top_eq] at gen

theorem selects (test : μ.CompletionTest) :
    ∃ R : SigmaSublocale X, OutsideCovered μ.nullPieces R ∧
      GeneratedByCountableSubcovers (SigmaSublocale R.Quotient) := by
  obtain ⟨u,fin,le⟩ := μ.finite_cover_of_test test
  exact ⟨_,fun A sub k => le_inf ((μ.le_nullCore_iff A).mpr k) (sub.trans le),
    h.generated_on u fin⟩

omit h in
noncomputable def interval (test : μ.CompletionTest) (h : μ.NullDifferences) :
    Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces :=
  let sel := (h.selects test).choose_spec
  sublocaleInterval μ.nullPieces_lower μ.nullPieces_closed sel.1 (comapOrderIso _) sel.2 test

theorem interval_apply (test : μ.CompletionTest)
    (A : Set.Iic (SupSet.sSup μ.nullPieces)) :
    h.interval test A = trace μ.nullPieces_lower A.val := rfl

theorem interval_symm (test : μ.CompletionTest) (I : BoundedJoinIdeal μ.nullPieces) :
    ((h.interval test).symm I).val = I.realize := rfl

theorem interval_iff :
    μ.CompletionTest ↔
      Nonempty (Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces) :=
  ⟨fun test => ⟨h.interval test⟩,fun ⟨e⟩ => μ.test_of_iso ((comapOrderIso _).trans e)⟩

omit h in
noncomputable def reconstruction (h : μ.NullDifferences) (test : μ.CompletionTest)
    (det : μ.NullDetects) : SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces :=
  let le (A : SigmaSublocale X) : A ≤ SupSet.sSup μ.nullPieces :=
    det.comparison fun _ _ z => _root_.le_sSup z
  let e : SigmaSublocale X ≃o Set.Iic (SupSet.sSup μ.nullPieces) :=
    ⟨⟨fun A => ⟨A,le A⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  e.trans (h.interval test)

theorem reconstruction_apply (test : μ.CompletionTest) (det : μ.NullDetects)
    (A : SigmaSublocale X) :
    h.reconstruction test det A = trace μ.nullPieces_lower A := rfl

theorem trace_iff :
    Function.Bijective (trace μ.nullPieces_lower) ↔ μ.CompletionTest ∧ μ.NullDetects := by
  constructor
  · intro b
    have d := (μ.detects_iff_trace).mpr b.1
    have iff (A B) : trace μ.nullPieces_lower A ≤ trace μ.nullPieces_lower B ↔ A ≤ B :=
      ⟨fun le => d.comparison fun p hp z => le (show (⟨p,z⟩ : μ.nullPieces) ∈
        (trace μ.nullPieces_lower A).val from hp),fun le _ hp => le_trans hp le⟩
    exact ⟨μ.test_of_iso (OrderIso.ofSurjective
      (OrderEmbedding.ofMapLEIff (trace μ.nullPieces_lower) iff) b.2),d⟩
  rintro ⟨test,det⟩
  exact (h.reconstruction test det).bijective

theorem test_iff_cover [μ.IsSigmaFiniteValuation] :
    μ.CompletionTest ↔ BoundedOff μ.nullPieces μ.nullCore :=
  test_iff_boundedOff μ.nullPieces_lower μ.nullPieces_closed μ.outsideCovered_core
    (comapOrderIso _) h.generated

universe u
omit h in
theorem representation_iff {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
    (h : μ.NullDifferences) :
    μ.CompletionTest ↔ ∃ Y : Type u, ∃ _ : SigmaFrame Y,
      Nonempty (SigmaSublocale Y ≃o BoundedJoinIdeal μ.nullPieces) :=
  ⟨fun test => ⟨_,inferInstance,⟨(comapOrderIso _).trans (h.interval test)⟩⟩,
    fun ⟨_,_,⟨e⟩⟩ => μ.test_of_iso e⟩

end NullDifferences
end SigmaValuation
