/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ErgodicUnique
import LocaleLean.Measure.RotationJoining
import LocaleLean.SigmaFrame.TensorSpatial
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Coin flips are disjoint from rotations

An ergodic system and an ergodic rotation of a compact group are disjoint exactly when their
product is ergodic (`disjoint_rotation_iff`).

The shift of a sequence of independent samples is disjoint from every ergodic rotation
(`shift_disjoint_rotation`), such as the rotation of the circle by an irrational angle. The
ordinary product of the two has other invariant laws: hold the samples constant and keep the
rotation (`ordinary_not_unique`). The product of the two random spaces has only one
(`random_unique`), and each of its regions that the two maps send into itself is null or
contains the random part of the product law (`random_zero_one`).

An ergodic product is not enough for disjointness. The shift of a sequence of coin flips has
an ergodic square, and it is not disjoint from itself (`shift_square`).
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open SigmaFrame SigmaFrame.Tensor
open scoped ENNReal SigmaFrame
universe u

namespace Joinings
noncomputable section

/-- The inverse of a bijective map of σ-frames. -/
def inverse {A B : Type*} [SigmaFrame A] [SigmaFrame B] (q : A →σ B) (h : Function.Bijective q) :
    B →σ A where
  toFun := Function.surjInv h.2
  map_inf' a b := h.1 <| (Function.surjInv_eq h.2 _).trans <| .symm <| (map_inf q _ _).trans <|
    congrArg₂ _ (Function.surjInv_eq h.2 a) (Function.surjInv_eq h.2 b)
  map_top' := h.1 <| (Function.surjInv_eq h.2 _).trans (map_top q).symm
  map_bot' := h.1 <| (Function.surjInv_eq h.2 _).trans q.map_bot.symm
  map_σSup' s := h.1 <| (Function.surjInv_eq h.2 _).trans <| .symm <| (q.map_σSup _).trans <|
    congrArg σSup (funext fun n => Function.surjInv_eq h.2 (s n))

theorem inverse_apply {A B : Type*} [SigmaFrame A] [SigmaFrame B] (q : A →σ B)
    (h : Function.Bijective q) (a : A) : inverse q h (q a) = a :=
  h.1 (Function.surjInv_eq h.2 _)

section Spaces
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem spatial_inl (U : Opens X) :
    (spatial (inl U : Opens X ⊗σ Opens Y) : Set (X × Y)) = Prod.fst ⁻¹' U := by
  have k := spatial_rect U (⊤ : Opens Y)
  rw [tmul_def, map_top, inf_top_eq] at k
  exact k.trans (Set.prod_univ)

theorem spatial_inr (V : Opens Y) :
    (spatial (inr V : Opens X ⊗σ Opens Y) : Set (X × Y)) = Prod.snd ⁻¹' V := by
  have k := spatial_rect (⊤ : Opens X) V
  rw [tmul_def, map_top, top_inf_eq] at k
  exact k.trans (Set.univ_prod)

/-- The comparison with the ordinary product respects maps. -/
theorem spatial_onFactors (f : C(X, X)) (g : C(Y, Y)) (W : Opens X ⊗σ Opens Y) :
    spatial (onFactors (comapHom f) (comapHom g) W) = comapHom (f.prodMap g) (spatial W) := by
  have e : spatial.comp (onFactors (comapHom f) (comapHom g)) =
      (comapHom (f.prodMap g)).comp spatial := by
    apply hom_ext <;> intro U <;> simp only [SigmaFrameHom.comp_apply] <;>
      apply SetLike.coe_injective
    · rw [onFactors_inl, spatial_inl]
      change _ = Prod.map f g ⁻¹' _
      rw [spatial_inl]; rfl
    · rw [onFactors_inr, spatial_inr]
      change _ = Prod.map f g ⁻¹' _
      rw [spatial_inr]; rfl
  exact DFunLike.congr_fun e W

variable [SecondCountableTopology X] [SecondCountableTopology Y] [RegularSpace X] [RegularSpace Y]
  [LocallyCompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {m : Measure X} {n : Measure Y} [IsProbabilityMeasure m] [IsProbabilityMeasure n]

omit [IsProbabilityMeasure n] in
/-- **A joining is an invariant measure on the ordinary product.** -/
theorem IsJoining.exists_measure {f : C(X, X)} {g : C(Y, Y)}
    {ρ : SigmaValuation (Opens X ⊗σ Opens Y)}
    (j : IsJoining (ofMeasure m) (ofMeasure n) (comapHom f) (comapHom g) ρ) :
    ∃ k : Measure (X × Y), IsFiniteMeasure k ∧ (∀ W, ofMeasure k (spatial W) = ρ W) ∧
      k.map Prod.fst = m ∧ MeasurePreserving (Prod.map f g) k k := by
  obtain ⟨k, hk⟩ := SigmaValuation.exists_measure (ρ.map (inverse spatial spatial_bijective))
  have val (W) : ofMeasure k (spatial W) = ρ W := by rw [hk, map_apply, inverse_apply]
  have fin : IsFiniteMeasure k := by
    refine isFiniteMeasure_of ?_
    rw [← map_top (spatial (X := X) (Y := Y)), val, ← map_top (inl : Opens X →σ _), j.left]
    exact (ofMeasure m).measure_ne_top _
  refine ⟨k, fin, val, ?_, ?_⟩
  · have := Measure.isFiniteMeasure_map k (Prod.fst : X × Y → X)
    refine measure_ext_opens (SigmaValuation.ext fun U => ?_)
    rw [← j.left, ← val]
    refine (Measure.map_apply measurable_fst U.isOpen.measurableSet).trans ?_
    rw [← spatial_inl (Y := Y)]; rfl
  · refine (measurePreserving_iff (f := f.prodMap g)).mpr fun U => ?_
    obtain ⟨W, rfl⟩ := spatial_surjective U
    rw [← spatial_onFactors, val, val, j.inv]

omit [LocallyCompactSpace Y] in
/-- The product of disjoint ergodic maps is ergodic. -/
theorem ergodic_prod_of_disjoint
    {f : C(X, X)} {g : C(Y, Y)} (ef : Ergodic f m) (eg : Ergodic g n)
    (dis : AreDisjoint (ofMeasure m) (ofMeasure n) (comapHom f) (comapHom g)) :
    Ergodic (Prod.map f g) (m.prod n) := by
  have only := onlyLaw_prod RegularFitted.isFitted_opens RegularFitted.isFitted_opens
    ((ergodic_iff_onlyLaw ef.toMeasurePreserving).mp ef)
    ((ergodic_iff_onlyLaw eg.toMeasurePreserving).mp eg)
    (measure_univ (μ := m)) (measure_univ (μ := n)) dis
  have pres := ef.toMeasurePreserving.prod eg.toMeasurePreserving
  refine (ergodic_iff_onlyLaw (f := f.prodMap g) pres).mpr fun l top le inv => ?_
  have fl : IsFiniteValuation l := ⟨top.trans_ne ((ofMeasure (m.prod n)).measure_ne_top _)⟩
  have tl : l.map spatial ⊤ = (ofMeasure m).prod (ofMeasure n) ⊤ := by
    rw [map_apply, map_top, top, ← spatial_mass, map_top spatial]
  have fl' : IsFiniteValuation (l.map spatial) :=
    ⟨by rw [map_apply, map_top]; exact l.measure_ne_top _⟩
  have full := (Random.ran_le_iff_full _ RegularFitted.isFitted_opens l).mp le
  refine map_injective spatial_surjective fun W => ?_
  rw [spatial_mass, ← map_apply]
  refine congrArg (fun k : SigmaValuation (Opens X ⊗σ Opens Y) => k W) (only _ tl ?_ fun W => ?_)
  · refine (Random.ran_le_iff_full _ (Tensor.isFitted RegularFitted.isFitted_opens
      RegularFitted.isFitted_opens) _).mpr fun W hW => ?_
    rw [map_apply, map_apply, map_top]
    exact full _ (by rw [spatial_mass, hW, ← spatial_mass, map_top spatial])
  · rw [map_apply, map_apply, spatial_onFactors, inv]

end Spaces

section Rotation
variable {X G : Type u} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X]
  [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsProbabilityMeasure m]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {h : Measure G} [h.IsAddLeftInvariant] [IsProbabilityMeasure h]

/-- The rotation by `c`. -/
def rotation (c : G) : C(G, G) := ⟨(c + ·), continuous_const_add c⟩

/-- **A rotation is disjoint from a system if the product is ergodic.** -/
theorem disjoint_rotation {f : C(X, X)} {c : G}
    (erg : Ergodic (Prod.map f (c + ·)) (m.prod h)) :
    AreDisjoint (ofMeasure m) (ofMeasure h) (comapHom f) (comapHom (rotation c)) := by
  intro ρ j
  obtain ⟨k, fin, val, fst, pres⟩ := j.exists_measure
  refine SigmaValuation.ext fun W => ?_
  rw [← val, eq_prod_of_fst erg fst pres, spatial_mass]

/-- **Disjointness from a rotation is ergodicity of the product.** -/
theorem disjoint_rotation_iff
    {f : C(X, X)} {c : G} (ef : Ergodic f m) (ec : Ergodic (c + ·) h) :
    AreDisjoint (ofMeasure m) (ofMeasure h) (comapHom f) (comapHom (rotation c)) ↔
      Ergodic (Prod.map f (c + ·)) (m.prod h) :=
  ⟨ergodic_prod_of_disjoint (g := rotation c) ef ec, disjoint_rotation⟩

end Rotation

section Shift
open MarkovChain
variable {α : Type u} [TopologicalSpace α]

/-- The shift of a sequence of samples. -/
def shift : C(ℕ → α, ℕ → α) := ⟨tail, continuous_pi fun n => continuous_apply (n + 1)⟩

variable [SecondCountableTopology α] [PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
  (m : Measure α) [IsProbabilityMeasure m]
  {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {h : Measure G} [h.IsAddLeftInvariant] [IsProbabilityMeasure h] {c : G}

/-- **Independent samples are disjoint from every ergodic rotation.** -/
theorem shift_disjoint_rotation (erg : Ergodic (c + ·) h) :
    AreDisjoint (ofMeasure (samples m)) (ofMeasure h) (comapHom shift) (comapHom (rotation c)) :=
  disjoint_rotation (f := shift) (ergodic_tail_prod m erg)

omit [PseudoMetrizableSpace α] in
theorem shift_pres (U : Opens (ℕ → α)) :
    ofMeasure (samples m) (comapHom shift U) = ofMeasure (samples m) U :=
  measurePreserving_iff (f := shift).mp (measurePreserving_tail m) U

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem rotation_pres (c : G) (V : Opens G) :
    ofMeasure h (comapHom (rotation c) V) = ofMeasure h V :=
  measurePreserving_iff (f := rotation c).mp (measurePreserving_add_left h c) V

/-- The product of the random space of the samples and the random space of the group. -/
abbrev RandomPair (h : Measure G) := RandomProduct (ofMeasure (samples m)) (ofMeasure h)

/-- One step on the product of the random spaces: shift the samples and rotate. -/
def pairStep (c : G) : RandomPair m h →σ RandomPair m h :=
  randomPair RegularFitted.isFitted_opens RegularFitted.isFitted_opens (shift_pres m)
    (rotation_pres (h := h) c)

/-- The product law on the product of the random spaces. -/
def pairLaw (h : Measure G) [IsProbabilityMeasure h] : SigmaValuation (RandomPair m h) :=
  randomProductLaw RegularFitted.isFitted_opens RegularFitted.isFitted_opens

theorem shift_onlyLaw : OnlyLaw (ofMeasure (samples m)) (comapHom shift) :=
  (ergodic_iff_onlyLaw (f := shift) (measurePreserving_tail m)).mp (ergodic_tail m)

omit [LocallyCompactSpace G] in
theorem rotation_onlyLaw (erg : Ergodic (c + ·) h) :
    OnlyLaw (ofMeasure h) (comapHom (rotation c)) :=
  (ergodic_iff_onlyLaw (f := rotation c) (measurePreserving_add_left h c)).mp erg

/-- **The pointless product has only one invariant law.** -/
theorem random_unique (erg : Ergodic (c + ·) h) {σ : SigmaValuation (RandomPair m h)}
    (top : σ ⊤ = 1) (inv : ∀ w, σ (pairStep m c w) = σ w) : σ = pairLaw m h :=
  (disjoint_iff_unique _ _ _ _ (shift_onlyLaw m) (rotation_onlyLaw erg) measure_univ
    measure_univ).mp (shift_disjoint_rotation m erg) σ top inv

/-- **The zero-one law for samples and a rotation together.** -/
theorem random_zero_one (erg : Ergodic (c + ·) h) {Z : SigmaSublocale (RandomPair m h)}
    (st : Z ≤ pullback (pairStep m c) Z) :
    (pairLaw m h).outerSub Z = 0 ∨ Random.ran (pairLaw m h) ≤ Z :=
  zero_one_of_disjoint _ _ _ _ (shift_onlyLaw m) (rotation_onlyLaw erg) measure_univ
    measure_univ (shift_disjoint_rotation m erg) st

omit [PseudoMetrizableSpace α] [LocallyCompactSpace G] in
/-- **The ordinary product has another invariant law**, unless the samples are constant. -/
theorem ordinary_not_unique {a : α} (ne : m ≠ Measure.dirac a) :
    ∃ l : SigmaValuation (Opens ((ℕ → α) × G)), l ⊤ = 1 ∧
      (∀ U, l (comapHom (shift.prodMap (rotation c)) U) = l U) ∧
      l ≠ ofMeasure ((samples m).prod h) := by
  let z : ℕ → α := fun _ => a
  have pz : MeasurePreserving (tail (α := α)) (Measure.dirac z) (Measure.dirac z) :=
    ⟨measurable_tail, Measure.map_dirac' measurable_tail z⟩
  refine ⟨ofMeasure ((Measure.dirac z).prod h), measure_univ, fun U => ?_, fun e => ne ?_⟩
  · exact measurePreserving_iff (f := shift.prodMap (rotation c)).mp
      (pz.prod (measurePreserving_add_left h c)) U
  · have k := congrArg (Measure.map Prod.fst) (measure_ext_opens e)
    rw [Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, one_smul, one_smul] at k
    have k := congrArg (Measure.map fun ω : ℕ → α => ω 0) k
    rw [Measure.map_dirac' (measurable_pi_apply 0)] at k
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => m) 0).map_eq.symm.trans k.symm)

omit [PseudoMetrizableSpace α] in
/-- **An ergodic square without disjointness.** -/
theorem shift_square {U : Opens α} (h0 : m U ≠ 0) (h1 : m U ≠ 1) :
    Ergodic (Prod.map tail tail) ((samples m).prod (samples m)) ∧
      ¬ AreDisjoint (ofMeasure (samples m)) (ofMeasure (samples m)) (comapHom shift)
        (comapHom shift) := by
  refine ⟨ergodic_tail_prod m (ergodic_tail m), ?_⟩
  let u : Opens (ℕ → α) := ⟨(fun ω => ω 0) ⁻¹' U, U.isOpen.preimage (continuous_apply 0)⟩
  have e : ofMeasure (samples m) u = m U :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => m) 0).measure_preimage
      U.isOpen.measurableSet.nullMeasurableSet
  exact not_disjoint_self (shift_pres m) (u := u) (e.trans_ne (measure_ne_top _ _))
    (e.trans_ne h0) (e.trans_ne h1)

end Shift

section Circle

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

theorem ergodic_irrational {a : ℝ} (irr : Irrational a) :
    Ergodic ((a : UnitAddCircle) + ·) volume := by
  rw [ergodic_add_left_iff_denseRange_zsmul, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irr

/-- **Fair coin flips are disjoint from an irrational rotation of the circle.** -/
theorem coins_disjoint_circle {a : ℝ} (irr : Irrational a) :
    AreDisjoint (ofMeasure CantorSpace.cantorMeasure) (ofMeasure (volume : Measure UnitAddCircle))
      (comapHom shift) (comapHom (rotation (a : UnitAddCircle))) :=
  shift_disjoint_rotation CantorSpace.fairCoin (ergodic_irrational irr)

end Circle
end
end Joinings
