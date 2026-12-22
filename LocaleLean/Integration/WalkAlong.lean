/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GeneralWalk
import LocaleLean.Integration.SimpleWalk
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Random walks along an action

Let a countable group act on a space, and let a recurrent random walk on the group
move the points. If the action respects null sets, the walk on the space satisfies
the zero-one law exactly when the action is ergodic (`along_iff_ergodic`).

* Flip a fair coin and apply `f` or its inverse. This satisfies the law exactly when
  `f` is ergodic, whether or not `f` is recurrent (`flip_iff_ergodic`,
  `flip_zero_one_iff`).
* Move a real number by `a`, `-a`, `b` or `-b`, all equally likely. If `a / b` is
  irrational, then for **every** locally finite measure that the two translations
  respect, the walk on the random space is minimal (`line_minimal`). For
  Lebesgue measure the zero-one law holds (`line_zero_one`). It fails if we also
  charge the points `m a + n b` (`line_not_zero_one`).
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace MarkovChain
noncomputable section

section Along
variable {α G X : Type*} [MeasurableSpace α] {m : Measure α}
  [AddGroup G] [MeasurableSpace X] {π : Measure X}
  {T : G → X → X} (T0 : ∀ x, T 0 x = x) (Tadd : ∀ g h x, T (g + h) x = T g (T h x))
  {ξ : α → G}

/-- Invariant sets of an action are null or have null complement. -/
def ErgodicAction (T : G → X → X) (π : Measure X) : Prop :=
  ∀ B, MeasurableSet B → (∀ g, T g ⁻¹' B = B) → π B = 0 ∨ π Bᶜ = 0

omit [MeasurableSpace α] [MeasurableSpace X] in
include Tadd in
/-- The walk on an orbit is the walk on the group. -/
theorem orbit_state (n : ℕ) (ω : ℕ → α) (g : G) (x : X) :
    ((chain fun a x => T (ξ a) x)^[n] (ω, T g x)).2 =
      T ((chain fun a g => ξ a + g)^[n] (ω, g)).2 x := by
  induction n generalizing ω g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change ((chain fun a x => T (ξ a) x)^[n] (tail ω, T (ξ (ω 0)) (T g x))).2 = _
    rw [← Tadd, ih]
    rfl

omit [MeasurableSpace X] in
include T0 Tadd in
/-- From every point, every point of its orbit is visited. -/
theorem visits_orbit (vis : Visits m fun a g => ξ a + g) (x : X) (g : G) :
    ∀ᵐ ω ∂samples m, ∃ n, ((chain fun a x => T (ξ a) x)^[n] (ω, x)).2 = T g x := by
  refine (vis 0 g).mono fun ω ⟨n, hn⟩ => ⟨n, ?_⟩
  conv_lhs => rw [← T0 x]
  rw [orbit_state Tadd, hn]

variable [IsProbabilityMeasure m] [Countable G] (qT : ∀ g, QuasiMeasurePreserving (T g) π π)

omit [IsProbabilityMeasure m] [AddGroup G] in
include qT in
theorem nonsingular_along : Nonsingular m π fun a x => T (ξ a) x := fun _ _ null =>
  (ae_all_iff.mpr fun g => (qT g).ae (measure_eq_zero_iff_ae_notMem.mp null)).mono fun _ hx =>
    measure_mono_null (t := ∅) (fun a ha => hx (ξ a) ha) measure_empty

variable [SFinite π] (mT : ∀ g, Measurable (T g))
  (mφ : Measurable fun p : α × X => T (ξ p.1) p.2)

omit [SFinite π] [IsProbabilityMeasure m] in
include T0 Tadd qT mT in
theorem liouville_along (lio : Liouville m fun a g => ξ a + g) (erg : ErgodicAction T π) :
    LiouvilleAE m π fun a x => T (ξ a) x := by
  intro h mh h1 sub
  -- on almost every orbit, `h` is constant
  have const : ∀ᵐ x ∂π, ∀ g, h (T g x) = h x := by
    refine (ae_all_iff.mpr fun g => (qT g).ae sub).mono fun x hx g => ?_
    have k := lio (fun g => h (T g x)) (fun _ => h1 _) (fun g => (hx g).trans_eq
      (lintegral_congr fun a => congrArg h (Tadd _ _ _).symm)) g 0
    rwa [T0] at k
  refine ae_const_of_levels fun θ => ?_
  let B : Set X := ⋂ g, T g ⁻¹' {x | h x ≤ θ}
  have mB : MeasurableSet B := .iInter fun g => mT g (measurableSet_le mh measurable_const)
  have inv (g) : T g ⁻¹' B = B := by
    ext x
    simp only [B, Set.mem_preimage, Set.mem_iInter]
    refine ⟨fun k j => ?_, fun k j => ?_⟩
    · have := k (j + -g)
      rwa [← Tadd, neg_add_cancel_right] at this
    · rw [← Tadd]; exact k _
  rcases erg B mB inv with z | z
  · refine .inr ?_
    filter_upwards [const, measure_eq_zero_iff_ae_notMem.mp z] with x c nx
    refine not_le.mp fun le => nx (Set.mem_iInter.mpr fun g => ?_)
    exact (c g).trans_le le
  · refine .inl ((measure_eq_zero_iff_ae_notMem.mp z).mono fun x nx => ?_)
    have k := Set.mem_iInter.mp (not_not.mp nx) 0
    rwa [Set.mem_preimage, T0] at k

include T0 Tadd qT mT mφ in
/-- **A recurrent walk along an action** satisfies the zero-one law exactly when the
action is ergodic. -/
theorem along_iff_ergodic (lio : Liouville m fun a g => ξ a + g) :
    TrivialAE m π (fun a x => T (ξ a) x) ↔ ErgodicAction T π := by
  refine ⟨fun tr B mB inv => ?_, fun erg => trivialAE_of_liouvilleAE mφ (nonsingular_along qT)
    (liouville_along T0 Tadd qT mT lio erg)⟩
  have k := tr (Set.univ ×ˢ B) (.prod .univ mB) fun z hz =>
    ⟨trivial, show z.2 ∈ T (ξ (z.1 0)) ⁻¹' B from (inv _).ge hz.2⟩
  have c : ((Set.univ : Set (ℕ → α)) ×ˢ B)ᶜ = Set.univ ×ˢ Bᶜ := by
    ext z; simp
  rwa [c, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul] at k

end Along

/-! ### Back and forth -/

section Flip
variable {X : Type*} (f : Equiv.Perm X)

/-- Heads apply `f`, tails undo it. -/
def flip (b : Bool) (x : X) : X := if b then f x else f.symm x

/-- One step up or down. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_add : (fun b n => sign b + n) = step := by
  funext b n
  cases b <;> simp [sign, step] <;> ring

theorem flip_eq : flip f = fun b x => (f ^ sign b) x := by
  funext b x
  cases b <;> simp [flip, sign]

variable [MeasurableSpace X] {π : Measure X} [SFinite π] (mf : Measurable f)
  (mf' : Measurable f.symm) (m : Measure Bool) [IsProbabilityMeasure m]

omit [SFinite π] in
theorem quasi_zpow (qf : QuasiMeasurePreserving f π π) (qf' : QuasiMeasurePreserving f.symm π π)
    (n : ℤ) : QuasiMeasurePreserving (f ^ n : Equiv.Perm X) π π := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact qf.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact qf'.iterate (n + 1)

include mf mf' in
theorem measurable_zpow (n : ℤ) : Measurable (f ^ n : Equiv.Perm X) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact mf.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact mf'.iterate (n + 1)

include mf mf' in
/-- **Applying a map or its inverse at random** satisfies the zero-one law exactly
when the map is ergodic. -/
theorem flip_iff_ergodic (qf : QuasiMeasurePreserving f π π)
    (qf' : QuasiMeasurePreserving f.symm π π) (fair : m {true} = m {false}) :
    TrivialAE m π (flip f) ↔ ∀ B, MeasurableSet B → f ⁻¹' B = B → π B = 0 ∨ π Bᶜ = 0 := by
  have mφ : Measurable fun p : Bool × X => (f ^ sign p.1) p.2 :=
    measurable_from_prod_countable_right fun b =>
      (measurable_zpow f mf mf' (sign b) :)
  have lio : Liouville m fun b n => sign b + n := by
    rw [sign_add]; exact fair_liouville m fair
  rw [flip_eq, along_iff_ergodic (T := fun n : ℤ => (f ^ n : Equiv.Perm X)) (fun x => rfl)
    (fun g h x => by rw [zpow_add]; rfl) (quasi_zpow f qf qf') (measurable_zpow f mf mf') mφ lio]
  refine forall₂_congr fun B _ => imp_congr ⟨fun h => by simpa using h 1, fun h n => ?_⟩ Iff.rfl
  have mem (x) : f x ∈ B ↔ x ∈ B := Set.ext_iff.mp h x
  have mem' (x) : f.symm x ∈ B ↔ x ∈ B := by rw [← mem, f.apply_symm_apply]
  ext x
  change (f ^ n) x ∈ B ↔ x ∈ B
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih => rw [zpow_add_one]; exact (ih _).trans (mem x)
  | pred n ih => rw [zpow_sub_one]; exact (ih _).trans (mem' x)

end Flip

section FlipSpace
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] (π : Measure X) [IsLocallyFiniteMeasure π] (f : X ≃ₜ X)
  (m : Measure Bool) [IsProbabilityMeasure m]

omit [SecondCountableTopology X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem flip_continuous : Continuous fun p : Bool × X => flip f.toEquiv p.1 p.2 := by
  refine continuous_prod_of_discrete_left.mpr fun b => ?_
  cases b
  · exact f.symm.continuous
  · exact f.continuous

omit [SecondCountableTopology X] [PseudoMetrizableSpace X] [BorelSpace X]
  [IsLocallyFiniteMeasure π] [IsProbabilityMeasure m] in
theorem flip_nonsingular (qf : QuasiMeasurePreserving f π π)
    (qf' : QuasiMeasurePreserving f.symm π π) : Nonsingular m π (flip f.toEquiv) := by
  rw [flip_eq]
  exact nonsingular_along (T := fun n : ℤ => (f.toEquiv ^ n : Equiv.Perm X))
    (quasi_zpow f.toEquiv qf qf')

/-- **Back and forth on the space without points.** Regions that the random choice
between `f` and its inverse sends into themselves are null or everything exactly when `f`
is ergodic. No recurrence of `f` is needed. -/
theorem flip_zero_one_iff (qf : QuasiMeasurePreserving f π π)
    (qf' : QuasiMeasurePreserving f.symm π π) (fair : m {true} = m {false}) :
    (∀ Z : SigmaSublocale (RandomStates m π),
      Stable (randomStates m π (flip_continuous f) (flip_nonsingular π f m qf qf')) Z →
        (statesLaw m π).outerSub Z = 0 ∨ Z = ⊤) ↔
      ∀ B, MeasurableSet B → f ⁻¹' B = B → π B = 0 ∨ π Bᶜ = 0 :=
  (zero_one_iff_visitsAE m π (flip_continuous f) _).trans
    ((trivialAE_iff_visitsAE (flip_continuous f).measurable
      (flip_nonsingular π f m qf qf')).symm.trans
      (flip_iff_ergodic f.toEquiv f.continuous.measurable f.symm.continuous.measurable m qf qf'
        fair))

end FlipSpace

/-! ### Two incommensurable steps on the line -/

section Line
open Polya

/-- Translate by `g 0 * a + g 1 * b`. -/
def slide (a b : ℝ) (g : Fin 2 → ℤ) (x : ℝ) : ℝ := g 0 * a + g 1 * b + x

/-- The step in the plane that belongs to an outcome. -/
def unit (c : Fin 2 × Bool) : Fin 2 → ℤ := Pi.single c.1 (if c.2 then 1 else -1)

/-- Move by `a`, `-a`, `b` or `-b`. -/
def lineStep (a b : ℝ) (c : Fin 2 × Bool) (x : ℝ) : ℝ := slide a b (unit c) x

theorem unit_add : (fun c g => unit c + g) = simple := funext₂ fun _ _ => add_comm _ _

theorem lineStep_apply (a b x : ℝ) : lineStep a b (0, true) x = x + a ∧
    lineStep a b (0, false) x = x - a ∧ lineStep a b (1, true) x = x + b ∧
    lineStep a b (1, false) x = x - b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lineStep, slide, unit] <;> ring

variable (a b : ℝ)

theorem slide_zero (x : ℝ) : slide a b 0 x = x := by simp [slide]

theorem slide_add (g h : Fin 2 → ℤ) (x : ℝ) :
    slide a b (g + h) x = slide a b g (slide a b h x) := by
  simp only [slide, Pi.add_apply, Int.cast_add]; ring

theorem slide_continuous (g : Fin 2 → ℤ) : Continuous (slide a b g) := continuous_const_add _

theorem lineStep_continuous : Continuous fun p : (Fin 2 × Bool) × ℝ => lineStep a b p.1 p.2 :=
  continuous_prod_of_discrete_left.mpr fun c => slide_continuous a b (unit c)

variable {a b} (irr : Irrational (a / b))

include irr in
/-- Every orbit is dense. -/
theorem dense_orbit : Dense (Set.range fun g : Fin 2 → ℤ => (g 0 * a + g 1 * b : ℝ)) := by
  refine (dense_addSubgroupClosure_pair_iff.mpr irr).mono fun x hx => ?_
  obtain ⟨p, q, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
  exact ⟨![p, q], by simp⟩

include irr in
/-- **From every point, every open set is visited.** -/
theorem line_visits_open (x : ℝ) {U : Set ℝ} (oU : IsOpen U) (ne : U.Nonempty) :
    ∀ᵐ ω ∂samples (neighbours 2), ∃ n, ((chain (lineStep a b))^[n] (ω, x)).2 ∈ U := by
  obtain ⟨y, hy⟩ := ne
  obtain ⟨_, hz, g, rfl⟩ := (dense_orbit irr).inter_open_nonempty ((· + x) ⁻¹' U)
    (oU.preimage (continuous_add_const x)) ⟨y - x, by simpa using hy⟩
  have vis : Visits (neighbours 2) fun c g => unit c + g := by
    rw [unit_add]; exact (simple_polya 2).mpr le_rfl
  exact (visits_orbit (T := slide a b) (slide_zero a b) (slide_add a b) vis x g).mono
    fun ω ⟨n, hn⟩ => ⟨n, by rw [show lineStep a b = fun c x => slide a b (unit c) x from rfl, hn]
                            exact hz⟩

/-- Lebesgue measure is respected. -/
theorem slide_volume (a b : ℝ) (g : Fin 2 → ℤ) :
    QuasiMeasurePreserving (slide a b g) volume volume :=
  (measurePreserving_add_left volume _).quasiMeasurePreserving

section Measures
variable (π : Measure ℝ)

theorem line_nonsingular (qT : ∀ g, QuasiMeasurePreserving (slide a b g) π π) :
    Nonsingular (neighbours 2) π (lineStep a b) :=
  nonsingular_along (T := slide a b) (ξ := unit) qT

variable [IsLocallyFiniteMeasure π] (qT : ∀ g, QuasiMeasurePreserving (slide a b g) π π)

include irr in
/-- **The walk on the line is minimal** for every measure that the translations
respect. -/
theorem line_minimal (Z : SigmaSublocale (RandomStates (neighbours 2) π))
    (st : Stable (randomStates (neighbours 2) π (lineStep_continuous a b)
      (line_nonsingular π qT)) Z) (ne : Z ≠ ⊥) : IsDense Z := by
  refine (minimal_iff_visits_open _ π _ _).mpr (fun U pos => .of_forall fun x => ?_) Z st ne
  exact line_visits_open irr x U.isOpen (nonempty_of_measure_ne_zero pos)

/-- The zero-one law is ergodicity of the two translations. -/
theorem line_zero_one_iff : (∀ Z : SigmaSublocale (RandomStates (neighbours 2) π),
    Stable (randomStates (neighbours 2) π (lineStep_continuous a b) (line_nonsingular π qT)) Z →
      (statesLaw (neighbours 2) π).outerSub Z = 0 ∨ Z = ⊤) ↔ ErgodicAction (slide a b) π := by
  have mφ := (lineStep_continuous a b).measurable
  rw [zero_one_iff_visitsAE, ← trivialAE_iff_visitsAE mφ (line_nonsingular π qT)]
  refine along_iff_ergodic (slide_zero a b) (slide_add a b) qT
    (fun g => (slide_continuous a b g).measurable) mφ ?_
  rw [unit_add]
  exact liouville_two

end Measures

include irr in
theorem slide_ergodic : ErgodicAction (slide a b) volume := by
  intro B mB inv
  by_contra! pos
  obtain ⟨_, ⟨g, rfl⟩, x, hx, out⟩ := Euclidean.exists_dense_translate (dense_orbit irr) mB
    mB.compl pos.1 pos.2
  exact out ((inv g).ge hx)

include irr in
/-- **For Lebesgue measure the zero-one law holds.** -/
theorem line_zero_one (Z : SigmaSublocale (RandomStates (neighbours 2) (volume : Measure ℝ)))
    (st : Stable (randomStates (neighbours 2) volume (lineStep_continuous a b)
      (line_nonsingular volume (slide_volume a b))) Z) :
    (statesLaw (neighbours 2) volume).outerSub Z = 0 ∨ Z = ⊤ :=
  (line_zero_one_iff volume (slide_volume a b)).mpr (slide_ergodic irr) Z st

variable (a b) in
/-- A finite measure that charges exactly the points `m a + n b`. -/
def orbitMeasure : Measure ℝ :=
  (Measure.sum fun g : Fin 2 → ℤ => Measure.dirac (slide a b g 0)).toFinite

theorem orbitMeasure_null {N : Set ℝ} (mN : MeasurableSet N) :
    orbitMeasure a b N = 0 ↔ ∀ g, slide a b g 0 ∉ N := by
  rw [orbitMeasure, toFinite_apply_eq_zero_iff, Measure.sum_apply _ mN, tsum_eq_zero_iff]
  refine forall_congr' fun g => ?_
  rw [Measure.dirac_apply' _ mN, Set.indicator_apply_eq_zero]
  exact ⟨fun h c => one_ne_zero (h c), fun h c => absurd c h⟩

instance : IsFiniteMeasure (orbitMeasure a b) := by unfold orbitMeasure; infer_instance

variable (a b) in
/-- Lebesgue measure with extra mass on the points `m a + n b`. -/
abbrev charged : Measure ℝ := volume + orbitMeasure a b

instance : IsLocallyFiniteMeasure (charged a b) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, fin⟩ := (volume : Measure ℝ).finiteAt_nhds x
  refine ⟨U, hU, ?_⟩
  rw [_root_.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨fin, measure_lt_top _ _⟩

theorem slide_charged (g : Fin 2 → ℤ) :
    QuasiMeasurePreserving (slide a b g) (charged a b) (charged a b) := by
  have mg := (slide_continuous a b g).measurable
  refine ⟨mg.aemeasurable, Measure.AbsolutelyContinuous.mk fun N mN null => ?_⟩
  rw [_root_.add_apply, add_eq_zero] at null
  rw [Measure.map_apply mg mN, _root_.add_apply, add_eq_zero]
  refine ⟨(slide_volume a b g).preimage_null null.1, (orbitMeasure_null (mg mN)).mpr fun h c => ?_⟩
  refine (orbitMeasure_null mN).mp null.2 (g + h) ?_
  rwa [slide_add]

/-- **For the charged measure the zero-one law fails**, although the walk is minimal. -/
theorem line_not_zero_one : ¬ ∀ Z : SigmaSublocale (RandomStates (neighbours 2) (charged a b)),
    Stable (randomStates (neighbours 2) (charged a b) (lineStep_continuous a b)
      (line_nonsingular (charged a b) slide_charged)) Z →
        (statesLaw (neighbours 2) (charged a b)).outerSub Z = 0 ∨ Z = ⊤ := by
  rw [line_zero_one_iff (charged a b) slide_charged]
  intro erg
  let O : Set ℝ := Set.range fun g : Fin 2 → ℤ => slide a b g 0
  have cO : O.Countable := Set.countable_range _
  have inv (g) : slide a b g ⁻¹' O = O := by
    ext x
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨-g + h, ?_⟩
      change slide a b (-g + h) 0 = x
      rw [slide_add, show slide a b h 0 = slide a b g x from hh, ← slide_add, neg_add_cancel,
        slide_zero]
    · rintro ⟨h, rfl⟩
      exact ⟨g + h, slide_add a b g h 0⟩
  rcases erg O cO.measurableSet inv with z | z <;> rw [_root_.add_apply, add_eq_zero] at z
  · exact (orbitMeasure_null cO.measurableSet).mp z.2 0 ⟨0, rfl⟩
  · have k : volume (Set.univ : Set ℝ) = 0 := by
      rw [← Set.union_compl_self O]
      exact measure_union_null (cO.measure_zero volume) z.1
    simp at k

end Line

end
end MarkovChain
