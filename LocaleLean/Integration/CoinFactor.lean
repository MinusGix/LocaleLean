/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CommonFactorJoining

/-! # Coin flips and a rotation have no common factor

Independent samples at all integer times, shifted, are disjoint from every ergodic rotation
(`twoSided_disjoint_rotation`). From any time on, the samples form a one-sided sequence, for
which this is known, and events that depend on the samples from some time on determine a
measure. So the two random systems have no nontrivial common factor
(`coins_circle_trivial`).
-/

open TopologicalSpace MeasureTheory ProbabilityTheory SigmaValuation SigmaSublocale
open SigmaFrame SigmaFrame.Tensor
open scoped ENNReal SigmaFrame
universe u

namespace Joinings
noncomputable section
open MarkovChain (samples tail)

section Samples
variable {α : Type u}

/-- The shift of samples at all integer times. -/
def twoSided [TopologicalSpace α] : (ℤ → α) ≃ₜ (ℤ → α) where
  toFun ω i := ω (i + 1)
  invFun ω i := ω (i - 1)
  left_inv ω := funext fun i => by simp
  right_inv ω := funext fun i => by simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

/-- The samples from time `-k` on. -/
def since (k : ℕ) (ω : ℤ → α) (i : ℕ) : α := ω (i - k)

variable [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]

theorem measurable_since (k : ℕ) : Measurable (since (α := α) k) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurePreserving_since (k : ℕ) :
    MeasurePreserving (since k) (BernoulliShift.samples m ℤ) (samples m) := by
  refine ⟨measurable_since k, ?_⟩
  have inj : Function.Injective fun i : ℕ => (i : ℤ) - k := fun i j h => by
    simpa using h
  have e := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i : ℕ => measurable_pi_apply ((i : ℤ) - k))).mp
      ((BernoulliShift.independent (ι := ℤ) m).precomp inj)
  have h (i : ℕ) : (BernoulliShift.samples m ℤ).map (fun x => x ((i : ℤ) - k)) = m :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => m) _).map_eq
  simp only [h] at e
  exact e

theorem measurePreserving_twoSided [TopologicalSpace α] :
    MeasurePreserving (twoSided (α := α)) (BernoulliShift.samples m ℤ)
      (BernoulliShift.samples m ℤ) :=
  BernoulliShift.measurePreserving_reindex m (add_left_injective (1 : ℤ))

/-- A finite measure is determined by the events that depend on the samples from some time
on. -/
theorem ext_since {G : Type*} [MeasurableSpace G] {k l : Measure ((ℤ → α) × G)}
    [IsFiniteMeasure k]
    (h : ∀ j : ℕ, k.map (Prod.map (since j) id) = l.map (Prod.map (since j) id)) : k = l := by
  have ms (j : ℕ) : Measurable (Prod.map (since (α := α) j) (id : G → G)) :=
    (measurable_since j).prodMap measurable_id
  let C : Set (Set ((ℤ → α) × G)) :=
    {A | ∃ j : ℕ, ∃ E, MeasurableSet E ∧ Prod.map (since j) id ⁻¹' E = A}
  have eq (j : ℕ) {E : Set ((ℕ → α) × G)} (mE : MeasurableSet E) :
      k (Prod.map (since j) id ⁻¹' E) = l (Prod.map (since j) id ⁻¹' E) := by
    rw [← Measure.map_apply (ms j) mE, h, Measure.map_apply (ms j) mE]
  have gen : (Prod.instMeasurableSpace : MeasurableSpace ((ℤ → α) × G)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have inC (j : ℕ) {E : Set ((ℕ → α) × G)} (mE : MeasurableSet E) :
          MeasurableSet[MeasurableSpace.generateFrom C] (Prod.map (since j) id ⁻¹' E) :=
        MeasurableSpace.measurableSet_generateFrom ⟨j, E, mE, rfl⟩
      refine sup_le ?_ ?_
      · rw [← measurable_iff_comap_le]
        refine @Measurable.of_eval _ _ _ (MeasurableSpace.generateFrom C) _ _ fun i => ?_
        intro B mB
        have k := inC i.natAbs
          (((measurable_pi_apply (i + i.natAbs).toNat).comp measurable_fst) mB)
        convert k using 1
        ext z
        change z.1 i ∈ B ↔ z.1 (((i + i.natAbs).toNat : ℤ) - i.natAbs) ∈ B
        rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
      · rw [← measurable_iff_comap_le]
        exact fun B mB => inC 0 (measurable_snd mB)
    · rintro _ ⟨j, E, mE, rfl⟩
      exact ms j mE
  -- events from time `-i` on are events from time `-(i + d)` on
  have shift (i d : ℕ) {E : Set ((ℕ → α) × G)} (mE : MeasurableSet E) :
      ∃ E', MeasurableSet E' ∧ Prod.map (since (i + d)) id ⁻¹' E' =
        Prod.map (since (α := α) i) (id : G → G) ⁻¹' E := by
    let t : (ℕ → α) → ℕ → α := fun ω n => ω (n + d)
    have mt : Measurable t := Measurable.of_eval fun _ => measurable_pi_apply _
    refine ⟨Prod.map t id ⁻¹' E, (mt.prodMap measurable_id) mE, ?_⟩
    ext z
    refine iff_of_eq (congrArg (· ∈ E) (Prod.ext (funext fun n => ?_) rfl))
    change z.1 (((n + d : ℕ) : ℤ) - (i + d : ℕ)) = z.1 ((n : ℤ) - i)
    refine congrArg z.1 ?_
    push_cast; ring
  refine ext_of_generate_finite C gen ?_ ?_ ?_
  · rintro _ ⟨i, E, mE, rfl⟩ _ ⟨j, F, mF, rfl⟩ -
    obtain ⟨E', mE', hE⟩ := shift i j mE
    obtain ⟨F', mF', hF⟩ := shift j i mF
    refine ⟨i + j, E' ∩ F', mE'.inter mF', ?_⟩
    rw [Set.preimage_inter, hE, add_comm i j, hF]
  · rintro _ ⟨j, E, mE, rfl⟩
    exact eq j mE
  · exact eq 0 .univ

end Samples

section Rotation
variable {α : Type u} [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α]
  [MeasurableSpace α] [BorelSpace α] (m : Measure α) [IsProbabilityMeasure m]
  {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {h : Measure G} [h.IsAddLeftInvariant] [IsProbabilityMeasure h] {c : G}

/-- **Independent samples at all integer times are disjoint from every ergodic rotation.** -/
theorem twoSided_disjoint_rotation (erg : Ergodic (c + ·) h) :
    AreDisjoint (ofMeasure (BernoulliShift.samples m ℤ)) (ofMeasure h)
      (comapHom (twoSided (α := α) : C(ℤ → α, ℤ → α))) (comapHom (rotation c)) := by
  intro ρ j
  obtain ⟨k, fin, val, fst, pres⟩ := j.exists_measure
  suffices k = (BernoulliShift.samples m ℤ).prod h by
    refine SigmaValuation.ext fun W => ?_
    rw [← val, this, spatial_mass]
  refine ext_since fun i => ?_
  have ms : Measurable (Prod.map (since (α := α) i) (id : G → G)) :=
    (measurable_since i).prodMap measurable_id
  have fin' := Measure.isFiniteMeasure_map k (Prod.map (since (α := α) i) (id : G → G))
  rw [((measurePreserving_since m i).prod (MeasurePreserving.id h)).map_eq]
  refine eq_prod_of_fst (T := tail) (c := c) (ergodic_tail_prod m erg) ?_ ?_
  · rw [Measure.map_map measurable_fst ms,
      show Prod.fst ∘ Prod.map (since i) id = since i ∘ (Prod.fst : (ℤ → α) × G → _) from rfl,
      ← Measure.map_map (measurable_since i) measurable_fst, fst]
    exact (measurePreserving_since m i).map_eq
  · have mt : Measurable (Prod.map (tail (α := α)) (c + · : G → G)) :=
      MarkovChain.measurable_tail.prodMap (measurable_const_add c)
    refine ⟨mt, ?_⟩
    have e : Prod.map tail (c + ·) ∘ Prod.map (since i) id =
        Prod.map (since (α := α) i) (id : G → G) ∘ Prod.map twoSided (c + ·) := by
      funext z
      refine Prod.ext (funext fun n => ?_) rfl
      change z.1 (((n + 1 : ℕ) : ℤ) - i) = z.1 ((n : ℤ) - i + 1)
      refine congrArg z.1 ?_
      push_cast; ring
    rw [Measure.map_map mt ms, e]
    exact (Measure.map_map ms pres.measurable).symm.trans (congrArg _ pres.map_eq)

end Rotation

instance : PolishSpace (ℤ → Bool) := by
  let := metrizableSpaceMetric (ℤ → Bool)
  infer_instance

/-- The rotation as a homeomorphism. -/
abbrev turn (c : UnitAddCircle) : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.addLeft c

theorem measurePreserving_turn (c : UnitAddCircle) : MeasurePreserving (turn c) volume volume :=
  measurePreserving_add_left volume c

/-- **Fair coin flips and an irrational rotation of the circle have no nontrivial common
factor.** -/
theorem coins_circle_trivial {a : ℝ} (irr : Irrational a) {W : Type} [SigmaFrame W]
    (c : RandomFactor (measurePreserving_twoSided CantorSpace.fairCoin)
      (measurePreserving_turn a) W)
    (w : W) : randomLaw (BernoulliShift.samples CantorSpace.fairCoin ℤ) (c.left w) = 0 ∨
      randomLaw (BernoulliShift.samples CantorSpace.fairCoin ℤ) (c.left w) = 1 :=
  trivial_of_disjoint _ _
    (twoSided_disjoint_rotation CantorSpace.fairCoin (ergodic_irrational irr)) c w

end
end Joinings
