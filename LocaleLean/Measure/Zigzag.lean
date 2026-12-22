/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.RelativeProduct

/-! # Which joinings come from a common factor?

Let `ρ` be a probability measure on `X × Y`. Start at a point `x`, choose `y` by the law of the
second coordinate given `x`, then `x'` by the law of the first coordinate given `y`, then `y'`
given `x'`. The measure is a *zigzag* measure if `y'` has the same law as `y`, for almost every
`x` (`IsZigzag`). A relation has the analogous property exactly when it is the fibre product of
two maps.

The same holds for measures: `ρ` is a zigzag measure exactly when it is the relatively
independent product over two maps to a common space (`isZigzag_iff`). The space can be taken to
be the space of measures on `X`. The point `y` goes to the law of `x'` given `y`, and the point
`x` goes to the law of `x'` given `x`. The two are equal almost surely (`IsZigzag.agree`).

If `ρ` is invariant under invertible maps then the maps act on the common space. So two systems
have a nontrivial measurable common factor exactly when they have a zigzag joining other than
the product (`measurable_factor_iff`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u

namespace Joinings
noncomputable section
variable {X Y V : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace V]

omit [Nonempty X] in
/-- Kernels with almost surely equal values on each set are almost surely equal. -/
theorem kernel_ae_ext {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {k l : Kernel A X} [IsFiniteKernel k] [IsFiniteKernel l]
    (h : ∀ B, MeasurableSet B → ∀ᵐ a ∂μ, k a B = l a B) : ∀ᵐ a ∂μ, k a = l a := by
  refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod fun {S B} mS mB => ?_)
  rw [Measure.compProd_apply_prod mS mB, Measure.compProd_apply_prod mS mB]
  exact lintegral_congr_ae (ae_restrict_of_ae (h B mB))

/-- The law of the second coordinate given the first. -/
def fwd (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Kernel X Y :=
  condDistrib Prod.snd Prod.fst ρ

instance (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : IsMarkovKernel (fwd ρ) := by
  unfold fwd; infer_instance

/-- The measure with the coordinates exchanged. -/
abbrev flipped (ρ : Measure (X × Y)) : Measure (Y × X) := ρ.map Prod.swap

instance (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (flipped ρ) :=
  ⟨by rw [Measure.map_apply measurable_swap .univ, preimage_univ, measure_univ]⟩

/-- The law of the first coordinate given the second. -/
abbrev bwd (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Kernel Y X := fwd (flipped ρ)

/-- Three steps back and forth have the same law as one. -/
def IsZigzag (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Prop :=
  ∀ᵐ x ∂ρ.map Prod.fst, (fwd ρ ∘ₖ (bwd ρ ∘ₖ fwd ρ)) x = fwd ρ x

section Pairing
variable {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {m : Measure X} [IsProbabilityMeasure m]
  {n : Measure Y} [IsProbabilityMeasure n]

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure m] in
theorem compProd_fwd (hm : ρ.map Prod.fst = m) : m ⊗ₘ fwd ρ = ρ := by
  rw [← hm, fwd, compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact Measure.map_id

omit [StandardBorelSpace X] [Nonempty X] in
theorem lintegral_fwd (hm : ρ.map Prod.fst = m) {φ : X × Y → ℝ≥0∞} (mφ : Measurable φ) :
    ∫⁻ z, φ z ∂ρ = ∫⁻ x, ∫⁻ y, φ (x, y) ∂fwd ρ x ∂m := by
  conv_lhs => rw [← compProd_fwd hm]
  exact Measure.lintegral_compProd mφ

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure n] in
theorem fst_flipped (hn : ρ.map Prod.snd = n) : (flipped ρ).map Prod.fst = n := by
  rw [Measure.map_map measurable_fst measurable_swap]; exact hn

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem lintegral_bwd (hn : ρ.map Prod.snd = n) {φ : X × Y → ℝ≥0∞} (mφ : Measurable φ) :
    ∫⁻ z, φ z ∂ρ = ∫⁻ y, ∫⁻ x, φ (x, y) ∂bwd ρ y ∂n := by
  have ms : Measurable fun z : Y × X => φ z.swap := mφ.comp measurable_swap
  have k := lintegral_fwd (fst_flipped hn) ms
  have l := lintegral_map (μ := ρ) ms measurable_swap
  exact l.symm.trans k

omit [StandardBorelSpace X] [Nonempty X] in
theorem lintegral_fwd_mul (hm : ρ.map Prod.fst = m) {φ : X → ℝ≥0∞} (mφ : Measurable φ)
    {ψ : Y → ℝ≥0∞} (mψ : Measurable ψ) :
    ∫⁻ z, φ z.1 * ψ z.2 ∂ρ = ∫⁻ x, φ x * ∫⁻ y, ψ y ∂fwd ρ x ∂m := by
  refine (lintegral_fwd (φ := fun z => φ z.1 * ψ z.2) hm
    ((mφ.comp measurable_fst).mul (mψ.comp measurable_snd))).trans ?_
  exact lintegral_congr fun x => lintegral_const_mul (φ x) mψ

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem lintegral_bwd_mul (hn : ρ.map Prod.snd = n) {φ : X → ℝ≥0∞} (mφ : Measurable φ)
    {ψ : Y → ℝ≥0∞} (mψ : Measurable ψ) :
    ∫⁻ z, φ z.1 * ψ z.2 ∂ρ = ∫⁻ y, ψ y * ∫⁻ x, φ x ∂bwd ρ y ∂n := by
  refine (lintegral_bwd (φ := fun z => φ z.1 * ψ z.2) hn
    ((mφ.comp measurable_fst).mul (mψ.comp measurable_snd))).trans ?_
  exact lintegral_congr fun y => (lintegral_mul_const (ψ y) mφ).trans (mul_comm _ _)

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure m] in
theorem lintegral_left (hm : ρ.map Prod.fst = m) {φ : X → ℝ≥0∞} (mφ : Measurable φ) :
    ∫⁻ z, φ z.1 ∂ρ = ∫⁻ x, φ x ∂m := by
  rw [← hm, lintegral_map mφ measurable_fst]

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure n] in
theorem lintegral_right (hn : ρ.map Prod.snd = n) {φ : Y → ℝ≥0∞} (mφ : Measurable φ) :
    ∫⁻ z, φ z.2 ∂ρ = ∫⁻ y, φ y ∂n := by
  rw [← hn, lintegral_map mφ measurable_snd]

omit [StandardBorelSpace X] [Nonempty X] in
theorem ae_fwd (hm : ρ.map Prod.fst = m) {P : X × Y → Prop} (h : ∀ᵐ z ∂ρ, P z) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂fwd ρ x, P (x, y) := by
  rw [← compProd_fwd hm] at h
  exact Measure.ae_ae_of_ae_compProd h

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem ae_bwd (hn : ρ.map Prod.snd = n) {P : X × Y → Prop} (h : ∀ᵐ z ∂ρ, P z) :
    ∀ᵐ y ∂n, ∀ᵐ x ∂bwd ρ y, P (x, y) := by
  refine ae_fwd (P := fun z => P z.swap) (fst_flipped hn) ?_
  have e : (flipped ρ).map Prod.swap = ρ := by
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  rw [← e] at h
  exact ae_of_ae_map measurable_swap.aemeasurable h

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure m] in
theorem ae_left (hm : ρ.map Prod.fst = m) {P : X → Prop} (h : ∀ᵐ x ∂m, P x) :
    ∀ᵐ z ∂ρ, P z.1 := by
  rw [← hm] at h; exact ae_of_ae_map measurable_fst.aemeasurable h

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure n] in
theorem ae_right (hn : ρ.map Prod.snd = n) {P : Y → Prop} (h : ∀ᵐ y ∂n, P y) :
    ∀ᵐ z ∂ρ, P z.2 := by
  rw [← hn] at h; exact ae_of_ae_map measurable_snd.aemeasurable h

omit [StandardBorelSpace X] [Nonempty X] in
theorem fwd_apply (hm : ρ.map Prod.fst = m) {A : Set X} (mA : MeasurableSet A) {B : Set Y}
    (mB : MeasurableSet B) : ∫⁻ x in A, fwd ρ x B ∂m = ρ (A ×ˢ B) := by
  rw [← Measure.compProd_apply_prod mA mB, compProd_fwd hm]

omit [StandardBorelSpace X] [Nonempty X] in
/-- The conditional law is the only kernel with this property. -/
theorem fwd_unique (hm : ρ.map Prod.fst = m) (k : Kernel X Y) [IsFiniteKernel k]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, k x B ∂m = ρ (A ×ˢ B)) :
    ∀ᵐ x ∂m, fwd ρ x = k x := by
  refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod fun {A B} mA mB => ?_)
  rw [Measure.compProd_apply_prod mA mB, Measure.compProd_apply_prod mA mB, fwd_apply hm mA mB,
    h A B mA mB]

omit [StandardBorelSpace X] [Nonempty X] in
/-- The conditional laws follow a pair of invertible maps. -/
theorem fwd_step (hm : ρ.map Prod.fst = m) (T : X ≃ᵐ X) (S : Y ≃ᵐ Y)
    (inv : MeasurePreserving (Prod.map T S) ρ ρ) :
    ∀ᵐ x ∂m, fwd ρ (T x) = (fwd ρ x).map S := by
  have pT : MeasurePreserving T m m := by
    refine ⟨T.measurable, ?_⟩
    rw [← hm, Measure.map_map T.measurable measurable_fst]
    change ρ.map (Prod.fst ∘ Prod.map T S) = _
    rw [← Measure.map_map measurable_fst inv.measurable, inv.map_eq]
  refine kernel_ae_ext (k := (fwd ρ).comap T T.measurable) (l := (fwd ρ).map S)
    (fun B mB => ?_) |>.mono fun x hx => hx.trans (Kernel.map_apply _ S.measurable x)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (((fwd ρ).comap T T.measurable).measurable_coe mB) (((fwd ρ).map S).measurable_coe mB)
    fun A mA _ => ?_
  have h1 : ∫⁻ x in A, (fwd ρ).comap T T.measurable x B ∂m = ρ ((T.symm ⁻¹' A) ×ˢ B) := by
    rw [← fwd_apply hm (T.symm.measurable mA) mB,
      ← pT.setLIntegral_comp_preimage (T.symm.measurable mA) ((fwd ρ).measurable_coe mB)]
    have : T ⁻¹' (T.symm ⁻¹' A) = A := by ext v; simp
    rw [this]; rfl
  have h2 : ∫⁻ x in A, (fwd ρ).map S x B ∂m = ρ (A ×ˢ (S ⁻¹' B)) := by
    rw [← fwd_apply hm mA (S.measurable mB)]
    exact lintegral_congr fun x => Kernel.map_apply' _ S.measurable _ mB
  rw [h1, h2, ← inv.measure_preimage ((T.symm.measurable mA).prod mB).nullMeasurableSet]
  congr 1
  ext z
  simp

end Pairing

/-! ### A zigzag measure has a common factor -/

section Forward
variable {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {m : Measure X} [IsProbabilityMeasure m]
  {n : Measure Y} [IsProbabilityMeasure n]

/-- The law of `x'` given `x`, after two steps. -/
def toLaw (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : X → Measure X := bwd ρ ∘ₖ fwd ρ

/-- The law of `x'` given `y`. -/
def toLaw' (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Y → Measure X := bwd ρ

theorem measurable_toLaw : Measurable (toLaw ρ) := (bwd ρ ∘ₖ fwd ρ).measurable
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem measurable_toLaw' : Measurable (toLaw' ρ) := (bwd ρ).measurable

theorem toLaw_apply (x : X) {A : Set X} (mA : MeasurableSet A) :
    toLaw ρ x A = ∫⁻ y, toLaw' ρ y A ∂fwd ρ x := Kernel.comp_apply' _ _ _ mA

/-- A square in truncated subtraction. -/
theorem sq_add_sq (a b : ℝ≥0∞) :
    a * a + b * b = 2 * (a * b) + ((a - b) + (b - a)) * ((a - b) + (b - a)) := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    by_cases t : a = ⊤
    · simp [t]
    · rw [tsub_eq_zero_of_le h, ENNReal.add_sub_cancel_left t]; ring
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    by_cases t : b = ⊤
    · simp [t]
    · rw [tsub_eq_zero_of_le h, ENNReal.add_sub_cancel_left t]; ring

variable (hm : ρ.map Prod.fst = m) (hn : ρ.map Prod.snd = n) (zig : IsZigzag ρ)

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure n] in
include hm hn in
/-- Two bounded functions with equal squares and product, on average, are equal. -/
theorem eq_of_squares {v : X → ℝ≥0∞} {w : Y → ℝ≥0∞} (mv : Measurable v) (mw : Measurable w)
    (v1 : ∀ x, v x ≤ 1) (h1 : ∫⁻ z, v z.1 * w z.2 ∂ρ = ∫⁻ x, v x * v x ∂m)
    (h2 : ∫⁻ x, v x * v x ∂m = ∫⁻ y, w y * w y ∂n) : ∀ᵐ z ∂ρ, v z.1 = w z.2 := by
  have mv' : Measurable fun z : X × Y => v z.1 := mv.comp measurable_fst
  have mw' : Measurable fun z : X × Y => w z.2 := mw.comp measurable_snd
  let d (z : X × Y) : ℝ≥0∞ := (v z.1 - w z.2) + (w z.2 - v z.1)
  have md : Measurable d := (mv'.sub mw').add (mw'.sub mv')
  have mdd : Measurable fun z => d z * d z := md.mul md
  have mvw : Measurable fun z : X × Y => v z.1 * w z.2 := mv'.mul mw'
  have mww : Measurable fun z : X × Y => w z.2 * w z.2 := mw'.mul mw'
  have mvv : Measurable fun x => v x * v x := mv.mul mv
  have mww' : Measurable fun y => w y * w y := mw.mul mw
  have total : ∫⁻ z, (v z.1 * v z.1 + w z.2 * w z.2) ∂ρ =
      2 * ∫⁻ z, v z.1 * w z.2 ∂ρ + ∫⁻ z, d z * d z ∂ρ := by
    rw [← lintegral_const_mul 2 mvw, ← lintegral_add_right _ mdd]
    exact lintegral_congr fun z => sq_add_sq (v z.1) (w z.2)
  have sum : ∫⁻ z, (v z.1 * v z.1 + w z.2 * w z.2) ∂ρ = 2 * ∫⁻ x, v x * v x ∂m := by
    rw [lintegral_add_right _ mww, lintegral_left hm mvv, lintegral_right hn mww', ← h2, two_mul]
  rw [sum, h1] at total
  have fin : 2 * ∫⁻ x, v x * v x ∂m ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    refine (lintegral_mono (g := fun _ => 1) fun x => mul_le_one' (v1 x) (v1 x)).trans ?_
    rw [lintegral_const, measure_univ, one_mul]
  have zero : ∫⁻ z, d z * d z ∂ρ = 0 :=
    ((ENNReal.add_right_inj fin).mp ((add_zero _).trans total)).symm
  filter_upwards [(lintegral_eq_zero_iff mdd).mp zero] with z hz
  obtain ⟨a, b⟩ := add_eq_zero.mp (mul_self_eq_zero.mp hz : d z = 0)
  exact le_antisymm (tsub_eq_zero_iff_le.mp a) (tsub_eq_zero_iff_le.mp b)

include hm hn in
/-- One exchange of the coordinates against a set. -/
theorem exchange {A : Set X} (mA : MeasurableSet A) {φ : Y → ℝ≥0∞} (mφ : Measurable φ) :
    ∫⁻ y, bwd ρ y A * φ y ∂n = ∫⁻ x in A, ∫⁻ y, φ y ∂fwd ρ x ∂m := by
  have mI : Measurable fun x => A.indicator (1 : X → ℝ≥0∞) x := measurable_one.indicator mA
  have k := (lintegral_bwd_mul hn mI mφ).symm.trans (lintegral_fwd_mul hm mI mφ)
  rw [← lintegral_indicator mA]
  refine Eq.trans (lintegral_congr fun y => ?_) (k.trans (lintegral_congr fun x => ?_))
  · rw [mul_comm]
    exact congrArg (φ y * ·) (lintegral_indicator_one mA).symm
  · by_cases hx : x ∈ A <;> simp [hx]

include hm hn zig in
theorem IsZigzag.agree_apply {A : Set X} (mA : MeasurableSet A) :
    ∀ᵐ z ∂ρ, toLaw ρ z.1 A = toLaw' ρ z.2 A := by
  have mw : Measurable fun y => bwd ρ y A := (bwd ρ).measurable_coe mA
  have mv : Measurable fun x => (bwd ρ ∘ₖ fwd ρ) x A := (bwd ρ ∘ₖ fwd ρ).measurable_coe mA
  have vw (x) : (bwd ρ ∘ₖ fwd ρ) x A = ∫⁻ y, bwd ρ y A ∂fwd ρ x := Kernel.comp_apply' _ _ _ mA
  have h1 := lintegral_fwd_mul hm mv mw
  have h1' := lintegral_bwd_mul hn mv mw
  simp only [← vw] at h1
  refine eq_of_squares hm hn mv mw (fun x => prob_le_one) h1 ?_
  have mk : Measurable fun y => ∫⁻ x, (bwd ρ ∘ₖ fwd ρ) x A ∂bwd ρ y := mv.lintegral_kernel
  rw [← h1, h1', exchange hm hn mA mk, exchange hm hn mA mw]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have zig' := zig
  rw [IsZigzag, hm] at zig'
  filter_upwards [zig'] with x hx
  conv_rhs => rw [← hx, Kernel.lintegral_comp _ _ _ mw,
    Kernel.lintegral_comp _ _ _ mw.lintegral_kernel]
  exact lintegral_congr fun y => lintegral_congr fun x => vw x

include hm hn zig in
/-- **Almost surely the two coordinates have the same image.** -/
theorem IsZigzag.agree : ∀ᵐ z ∂ρ, toLaw ρ z.1 = toLaw' ρ z.2 :=
  kernel_ae_ext (k := (bwd ρ ∘ₖ fwd ρ).comap Prod.fst measurable_fst)
    (l := (bwd ρ).comap Prod.snd measurable_snd) fun _ mA => zig.agree_apply hm hn mA

include hm hn zig in
theorem IsZigzag.same : m.map (toLaw ρ) = n.map (toLaw' ρ) := by
  rw [← hm, ← hn, Measure.map_map measurable_toLaw measurable_fst,
    Measure.map_map measurable_toLaw' measurable_snd]
  exact Measure.map_congr (zig.agree hm hn)

include hm hn zig in
/-- **A zigzag measure is the relatively independent product over its common factor.** -/
theorem IsZigzag.eq_relProd : ρ = relProd m n (toLaw ρ) (toLaw' ρ) := by
  have mp : Measurable (toLaw ρ) := measurable_toLaw
  have mq : Measurable (toLaw' ρ) := measurable_toLaw'
  have agree := zig.agree hm hn
  have same := zig.same hm hn
  have zig' := zig
  rw [IsZigzag, hm] at zig'
  have fin := Measure.isFiniteMeasure_map m (toLaw ρ)
  refine Measure.ext_prod fun {A B} mA mB => ?_
  let g (v : Measure X) : ℝ≥0∞ := ∫⁻ x, fwd ρ x B ∂v
  have mB' : Measurable fun x => fwd ρ x B := (fwd ρ).measurable_coe mB
  have mg : Measurable g := Measure.measurable_lintegral mB'
  have gp : ∀ᵐ x ∂m, g (toLaw ρ x) = fwd ρ x B := by
    filter_upwards [zig'] with x hx
    conv_rhs => rw [← hx, Kernel.comp_apply' _ _ _ mB]
    rfl
  -- the law of `x` given its image is that image
  have h1 : ∀ᵐ v ∂m.map (toLaw ρ), over m (toLaw ρ) v A = v A := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((over m _).measurable_coe mA)
      (Measure.measurable_coe mA) fun S mS _ => ?_
    rw [over_apply mp mS mA, setLIntegral_map mS (Measure.measurable_coe mA) mp]
    have e1 : ∫⁻ x in toLaw ρ ⁻¹' S, toLaw ρ x A ∂m =
        ∫⁻ z in Prod.fst ⁻¹' (toLaw ρ ⁻¹' S), toLaw ρ z.1 A ∂ρ := by
      rw [← hm]
      exact setLIntegral_map (mp mS) ((bwd ρ ∘ₖ fwd ρ).measurable_coe mA) measurable_fst
    have e2 : ∫⁻ z in Prod.fst ⁻¹' (toLaw ρ ⁻¹' S), toLaw ρ z.1 A ∂ρ =
        ∫⁻ z in Prod.snd ⁻¹' (toLaw' ρ ⁻¹' S), toLaw' ρ z.2 A ∂ρ := by
      rw [setLIntegral_congr (t := Prod.snd ⁻¹' (toLaw' ρ ⁻¹' S))
        (agree.mono fun z hz => iff_of_eq (congrArg (· ∈ S) hz))]
      exact lintegral_congr_ae (ae_restrict_of_ae (agree.mono fun z hz =>
        congrArg (fun μ : Measure X => μ A) hz))
    have e3 : ∫⁻ z in Prod.snd ⁻¹' (toLaw' ρ ⁻¹' S), toLaw' ρ z.2 A ∂ρ =
        ∫⁻ y in toLaw' ρ ⁻¹' S, bwd ρ y A ∂n := by
      rw [← hn]
      exact (setLIntegral_map (mq mS) ((bwd ρ).measurable_coe mA) measurable_snd).symm
    rw [e1, e2, e3, fwd_apply (fst_flipped hn) (mq mS) mA,
      Measure.map_apply measurable_swap ((mq mS).prod mA), ← hm,
      Measure.map_apply measurable_fst ((mp mS).inter mA)]
    refine measure_congr (agree.mono fun z hz => ?_)
    change (toLaw ρ z.1 ∈ S ∧ z.1 ∈ A) ↔ (toLaw' ρ z.2 ∈ S ∧ z.1 ∈ A)
    rw [hz]
  have h2 : ∀ᵐ v ∂m.map (toLaw ρ), over n (toLaw' ρ) v B = g v := by
    rw [same]
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((over n _).measurable_coe mB)
      mg fun S mS _ => ?_
    rw [over_apply mq mS mB, ← same, setLIntegral_map mS mg mp,
      lintegral_congr_ae (ae_restrict_of_ae gp), fwd_apply hm (mp mS) mB, ← hn,
      Measure.map_apply measurable_snd ((mq mS).inter mB)]
    refine measure_congr (agree.mono fun z hz => ?_)
    change (toLaw' ρ z.2 ∈ S ∧ z.2 ∈ B) ↔ (toLaw ρ z.1 ∈ S ∧ z.2 ∈ B)
    rw [hz]
  rw [relProd_apply mA mB]
  have mI : Measurable fun y => B.indicator (1 : Y → ℝ≥0∞) y := measurable_one.indicator mB
  have mv : Measurable fun x => toLaw ρ x A := (bwd ρ ∘ₖ fwd ρ).measurable_coe mA
  have mw : Measurable fun y => toLaw' ρ y A := (bwd ρ).measurable_coe mA
  have mvg : Measurable fun v : Measure X => v A * g v := (Measure.measurable_coe mA).mul mg
  have ind (μ : Measure Y) : ∫⁻ y, B.indicator 1 y ∂μ = μ B := lintegral_indicator_one mB
  have e'' : ∫⁻ z, toLaw' ρ z.2 A * B.indicator 1 z.2 ∂ρ = ρ (A ×ˢ B) := by
    refine (lintegral_right (φ := fun y => toLaw' ρ y A * B.indicator 1 y) hn
      (mw.mul mI)).trans ((exchange hm hn mA mI).trans ?_)
    simp only [ind]
    exact fwd_apply hm mA mB
  symm
  calc ∫⁻ v, over m (toLaw ρ) v A * over n (toLaw' ρ) v B ∂m.map (toLaw ρ)
      = ∫⁻ v, v A * g v ∂m.map (toLaw ρ) := lintegral_congr_ae (by
        filter_upwards [h1, h2] with v k1 k2
        rw [k1, k2])
    _ = ∫⁻ x, toLaw ρ x A * g (toLaw ρ x) ∂m := lintegral_map mvg mp
    _ = ∫⁻ x, toLaw ρ x A * ∫⁻ y, B.indicator 1 y ∂fwd ρ x ∂m :=
        lintegral_congr_ae (gp.mono fun x hx => by
          change toLaw ρ x A * g (toLaw ρ x) = _
          rw [hx]
          exact congrArg _ (ind _).symm)
    _ = ∫⁻ z, toLaw ρ z.1 A * B.indicator 1 z.2 ∂ρ := (lintegral_fwd_mul hm mv mI).symm
    _ = ∫⁻ z, toLaw' ρ z.2 A * B.indicator 1 z.2 ∂ρ :=
        lintegral_congr_ae (agree.mono fun z hz =>
          congrArg (fun μ : Measure X => μ A * B.indicator 1 z.2) hz)
    _ = ρ (A ×ˢ B) := e''

end Forward

/-! ### Relatively independent products are zigzag measures -/

section Backward
variable {m : Measure X} [IsProbabilityMeasure m] {n : Measure Y} [IsProbabilityMeasure n]
  {p : X → V} {q : Y → V} (mp : Measurable p) (mq : Measurable q) (same : m.map p = n.map q)

include mp in
theorem lintegral_over {g : V → ℝ≥0∞} (mg : Measurable g) {A : Set X} (mA : MeasurableSet A) :
    ∫⁻ x in A, g (p x) ∂m = ∫⁻ v, over m p v A * g v ∂m.map p := by
  have mI : Measurable fun x => A.indicator (1 : X → ℝ≥0∞) x := measurable_one.indicator mA
  have mφ : Measurable fun z : V × X => A.indicator (1 : X → ℝ≥0∞) z.2 * g z.1 :=
    (mI.comp measurable_snd).mul (mg.comp measurable_fst)
  have e : m.map p ⊗ₘ over m p = m.map fun x => (p x, x) :=
    compProd_map_condDistrib mp.aemeasurable aemeasurable_id
  have mpi : Measurable fun x => (p x, x) := mp.prodMk measurable_id
  have k := congrArg (fun μ => ∫⁻ z, A.indicator (1 : X → ℝ≥0∞) z.2 * g z.1 ∂μ) e
  rw [Measure.lintegral_compProd mφ, lintegral_map mφ mpi] at k
  rw [← lintegral_indicator mA]
  refine Eq.trans (lintegral_congr fun x => ?_) (k.symm.trans (lintegral_congr fun v => ?_))
  · by_cases hx : x ∈ A <;> simp [hx]
  · change ∫⁻ x, A.indicator 1 x * g v ∂_ = _
    rw [lintegral_mul_const _ mI, lintegral_indicator_one mA]

include mp in
theorem map_fst_relProd : (relProd m n p q).map Prod.fst = m := by
  refine Measure.ext fun A mA => ?_
  rw [Measure.map_apply measurable_fst mA, ← fst_relProd (n := n) (q := q) mp mA, prod_univ]

include mq same in
theorem map_snd_relProd : (relProd m n p q).map Prod.snd = n := by
  refine Measure.ext fun B mB => ?_
  rw [Measure.map_apply measurable_snd mB, ← snd_relProd (m := m) (p := p) mq same mB, univ_prod]

include mq same in
theorem flipped_relProd : flipped (relProd m n p q) = relProd n m q p := by
  have := isProbabilityMeasure_relProd (m := n) (n := m) (q := p) mq
  refine (Measure.ext_prod fun {B A} mB mA => ?_).symm
  rw [Measure.map_apply measurable_swap (mB.prod mA), preimage_swap_prod, relProd_apply mB mA,
    relProd_apply mA mB, same]
  exact lintegral_congr fun v => mul_comm _ _

include mp in
theorem fwd_relProd [IsProbabilityMeasure (relProd m n p q)] :
    ∀ᵐ x ∂m, fwd (relProd m n p q) x = over n q (p x) := by
  refine fwd_unique (map_fst_relProd mp) ((over n q).comap p mp) fun A B mA mB => ?_
  rw [relProd_apply mA mB]
  exact lintegral_over mp ((over n q).measurable_coe mB) mA

include mp mq same in
/-- A number that depends on the common image is the same for both coordinates. -/
theorem relProd_agree {g : V → ℝ≥0∞} (mg : Measurable g) :
    ∀ᵐ z ∂relProd m n p q, g (p z.1) = g (q z.2) := by
  have one (r : ℚ) : ∀ᵐ z ∂relProd m n p q,
      ¬ (g (p z.1) < ENNReal.ofReal r ∧ ¬ g (q z.2) < ENNReal.ofReal r) := by
    have k := relProd_apart (m := m) (n := n) mp mq same
      (mg (measurableSet_Iio (a := ENNReal.ofReal r)))
    exact measure_eq_zero_iff_ae_notMem.mp k
  have two (r : ℚ) : ∀ᵐ z ∂relProd m n p q,
      ¬ (¬ g (p z.1) < ENNReal.ofReal r ∧ g (q z.2) < ENNReal.ofReal r) := by
    have k := relProd_apart' (m := m) (n := n) mp mq same
      (mg (measurableSet_Iio (a := ENNReal.ofReal r)))
    exact measure_eq_zero_iff_ae_notMem.mp k
  filter_upwards [ae_all_iff.mpr one, ae_all_iff.mpr two] with z h1 h2
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨r, -, a, b⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    exact h1 r ⟨a, not_lt.mpr b.le⟩
  · obtain ⟨r, -, a, b⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    exact h2 r ⟨not_lt.mpr b.le, a⟩

include mp mq same in
/-- **A relatively independent product is a zigzag measure.** -/
theorem isZigzag_relProd [IsProbabilityMeasure (relProd m n p q)] :
    IsZigzag (relProd m n p q) := by
  set ρ := relProd m n p q with hρ
  have hm : ρ.map Prod.fst = m := map_fst_relProd mp
  have hn : ρ.map Prod.snd = n := map_snd_relProd mq same
  rw [IsZigzag, hm]
  refine kernel_ae_ext fun B mB => ?_
  let g (v : V) : ℝ≥0∞ := over n q v B
  have mg : Measurable g := (over n q).measurable_coe mB
  have f0 : ∀ᵐ x ∂m, fwd ρ x B = g (p x) := (fwd_relProd mp).mono fun x hx => by rw [hx]
  have agree : ∀ᵐ z ∂ρ, g (p z.1) = g (q z.2) := relProd_agree mp mq same mg
  -- one step back
  have f1 : ∀ᵐ y ∂n, ∫⁻ x, fwd ρ x B ∂bwd ρ y = g (q y) := by
    filter_upwards [ae_bwd hn (ae_left hm f0), ae_bwd hn agree] with y h1 h2
    rw [lintegral_congr_ae (g := fun _ => g (q y))
      (by filter_upwards [h1, h2] with x a b; exact a.trans b), lintegral_const, measure_univ,
      mul_one]
  filter_upwards [ae_fwd hm (ae_right hn f1), ae_fwd hm agree, f0] with x h1 h2 h3
  rw [Kernel.comp_apply' _ _ _ mB, Kernel.lintegral_comp _ _ _ ((fwd ρ).measurable_coe mB), h3,
    lintegral_congr_ae (g := fun _ => g (p x))
      (by filter_upwards [h1, h2] with y a b; exact a.trans b.symm), lintegral_const,
    measure_univ, mul_one]

end Backward

/-- **The zigzag measures are the relatively independent products.** -/
theorem isZigzag_iff {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {ρ : Measure (X × Y)}
    [IsProbabilityMeasure ρ] {m : Measure X} [IsProbabilityMeasure m] {n : Measure Y}
    [IsProbabilityMeasure n] (hm : ρ.map Prod.fst = m) (hn : ρ.map Prod.snd = n) :
    IsZigzag ρ ↔ ∃ (V : Type u) (_ : MeasurableSpace V) (p : X → V) (q : Y → V),
      Measurable p ∧ Measurable q ∧ m.map p = n.map q ∧ ρ = relProd m n p q := by
  constructor
  · exact fun zig => ⟨Measure X, inferInstance, toLaw ρ, toLaw' ρ, measurable_toLaw,
      measurable_toLaw', zig.same hm hn, zig.eq_relProd hm hn⟩
  · rintro ⟨V, _, p, q, mp, mq, same, rfl⟩
    exact isZigzag_relProd mp mq same

/-! ### Systems -/

section Systems
variable {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {m : Measure X} [IsProbabilityMeasure m] {n : Measure Y} [IsProbabilityMeasure n]

/-- Two measurable maps to a common space that respect the laws and, almost surely, the
maps. -/
structure MeasurableFactor (m : Measure X) (n : Measure Y) (T : X → X) (S : Y → Y)
    (V : Type u) [MeasurableSpace V] where
  /-- The map from the first system. -/
  left : X → V
  /-- The map from the second system. -/
  right : Y → V
  /-- The map of the factor. -/
  step : V ≃ᵐ V
  measurable_left : Measurable left
  measurable_right : Measurable right
  same : m.map left = n.map right
  left_step : ∀ᵐ x ∂m, left (T x) = step (left x)
  right_step : ∀ᵐ y ∂n, right (S y) = step (right y)

/-- An invertible map acts on measures. -/
def onMeasures (T : X ≃ᵐ X) : Measure X ≃ᵐ Measure X where
  toFun := Measure.map T
  invFun := Measure.map T.symm
  left_inv _ := T.map_symm_map
  right_inv _ := T.map_map_symm
  measurable_toFun := Measure.measurable_map _ T.measurable
  measurable_invFun := Measure.measurable_map _ T.symm.measurable

/-- **A zigzag joining has a common factor.** -/
def IsZigzag.factor {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] (zig : IsZigzag ρ)
    (hm : ρ.map Prod.fst = m) (hn : ρ.map Prod.snd = n) {T : X ≃ᵐ X} {S : Y ≃ᵐ Y}
    (inv : MeasurePreserving (Prod.map T S) ρ ρ) :
    MeasurableFactor m n T S (Measure X) where
  left := toLaw ρ
  right := toLaw' ρ
  step := onMeasures T
  measurable_left := measurable_toLaw
  measurable_right := measurable_toLaw'
  same := zig.same hm hn
  left_step := by
    refine kernel_ae_ext (k := (bwd ρ ∘ₖ fwd ρ).comap T T.measurable)
      (l := (bwd ρ ∘ₖ fwd ρ).map T) (fun A mA => ?_) |>.mono fun x hx =>
        hx.trans (Kernel.map_apply _ T.measurable x)
    have inv' : MeasurePreserving (Prod.map S T) (flipped ρ) (flipped ρ) := by
      refine ⟨S.measurable.prodMap T.measurable, ?_⟩
      rw [Measure.map_map (S.measurable.prodMap T.measurable) measurable_swap]
      change ρ.map (Prod.swap ∘ Prod.map T S) = _
      rw [← Measure.map_map measurable_swap inv.measurable, inv.map_eq]
    have back := fwd_step (fst_flipped hn) S T inv'
    have agree := zig.agree hm hn
    have all : ∀ᵐ z ∂ρ, toLaw ρ (T z.1) A = (bwd ρ ∘ₖ fwd ρ).map T z.1 A := by
      filter_upwards [agree, inv.quasiMeasurePreserving.ae agree, ae_right hn back]
        with z h1 h2 h3
      rw [Kernel.map_apply _ T.measurable]
      change _ = (toLaw ρ z.1).map T A
      rw [h1]
      exact (congrArg (fun μ : Measure X => μ A) h2).trans
        (congrArg (fun μ : Measure X => μ A) h3)
    rw [← hm]
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
      (((bwd ρ ∘ₖ fwd ρ).comap T T.measurable).measurable_coe mA)
      (((bwd ρ ∘ₖ fwd ρ).map T).measurable_coe mA))).mpr all
  right_step := by
    have inv' : MeasurePreserving (Prod.map S T) (flipped ρ) (flipped ρ) := by
      refine ⟨S.measurable.prodMap T.measurable, ?_⟩
      rw [Measure.map_map (S.measurable.prodMap T.measurable) measurable_swap]
      change ρ.map (Prod.swap ∘ Prod.map T S) = _
      rw [← Measure.map_map measurable_swap inv.measurable, inv.map_eq]
    exact fwd_step (fst_flipped hn) S T inv'

/-- If every event of the common space is trivial then the relative product is the product. -/
theorem relProd_eq_prod {V : Type*} [MeasurableSpace V] {p : X → V} {q : Y → V}
    (mp : Measurable p) (mq : Measurable q) (same : m.map p = n.map q)
    (triv : ∀ S, MeasurableSet S → m (p ⁻¹' S) = 0 ∨ m (p ⁻¹' S) = 1) :
    relProd m n p q = m.prod n := by
  have prob := isProbabilityMeasure_relProd (m := m) (n := n) (q := q) mp
  have fin := Measure.isFiniteMeasure_map m p
  refine Measure.ext_prod fun {A B} mA mB => ?_
  have h : ∀ᵐ v ∂m.map p, over m p v A = m A := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((over m p).measurable_coe mA)
      measurable_const fun S mS _ => ?_
    rw [over_apply mp mS mA, setLIntegral_const, Measure.map_apply mp mS]
    rcases triv S mS with h | h
    · rw [h, mul_zero]; exact measure_mono_null inter_subset_left h
    · rw [h, mul_one, inter_comm]
      exact measure_inter_conull ((prob_compl_eq_zero_iff (mp mS)).mpr h)
  rw [relProd_apply mA mB, Measure.prod_prod,
    lintegral_congr_ae (g := fun v => m A * over n q v B)
      (h.mono fun v hv => by rw [hv]),
    lintegral_const_mul _ ((over n q).measurable_coe mB), same, ← setLIntegral_univ,
    over_apply mq .univ mB, preimage_univ, univ_inter]

/-- **Two systems have a nontrivial measurable common factor exactly when they have a zigzag
joining other than the product.** -/
theorem measurable_factor_iff {T : X ≃ᵐ X} {S : Y ≃ᵐ Y} (pT : MeasurePreserving T m m)
    (pS : MeasurePreserving S n n) :
    (∃ (V : Type u) (_ : MeasurableSpace V) (c : MeasurableFactor m n T S V) (E : Set V),
      MeasurableSet E ∧ m (c.left ⁻¹' E) ≠ 0 ∧ m (c.left ⁻¹' E) ≠ 1) ↔
    ∃ (ρ : Measure (X × Y)) (_ : IsProbabilityMeasure ρ), ρ.map Prod.fst = m ∧
      ρ.map Prod.snd = n ∧ MeasurePreserving (Prod.map T S) ρ ρ ∧ IsZigzag ρ ∧ ρ ≠ m.prod n := by
  constructor
  · rintro ⟨V, _, c, E, mE, h0, h1⟩
    have mp := c.measurable_left
    have mq := c.measurable_right
    have prob := isProbabilityMeasure_relProd (m := m) (n := n) (q := c.right) mp
    refine ⟨relProd m n c.left c.right, prob, map_fst_relProd mp, map_snd_relProd mq c.same,
      measurePreserving_relProd mp mq c.same pT pS c.step c.left_step c.right_step,
      isZigzag_relProd mp mq c.same, fun e => ?_⟩
    have k := relProd_apart (m := m) (n := n) mp mq c.same mE
    rw [e, Measure.prod_prod, ← Measure.map_apply mq mE.compl, ← c.same,
      Measure.map_apply mp mE.compl, preimage_compl, mul_eq_zero,
      prob_compl_eq_zero_iff (mp mE)] at k
    exact k.elim h0 h1
  · rintro ⟨ρ, prob, hm, hn, inv, zig, ne⟩
    refine ⟨Measure X, inferInstance, zig.factor hm hn inv, ?_⟩
    by_contra none
    refine ne ((zig.eq_relProd hm hn).trans (relProd_eq_prod measurable_toLaw measurable_toLaw'
      (zig.same hm hn) fun E mE => ?_))
    by_contra h
    rw [not_or] at h
    exact none ⟨E, mE, h.1, h.2⟩

end Systems
end
end Joinings
