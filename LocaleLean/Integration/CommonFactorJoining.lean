/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CommonFactor
import LocaleLean.Integration.RotationDisjoint
import LocaleLean.Integration.WalkAlong
import LocaleLean.Measure.Zigzag

/-! # Every common factor is a region with a joining

Let two homeomorphisms of Polish spaces preserve probability measures. The fibre product of any
common factor of the two random systems carries a joining (`exists_joining_on_fibre`). The
factor can be any σ-frame, and its map need not be invertible.

So the systems have a nontrivial common factor exactly when for some joining an event of the
first system of intermediate probability is almost surely equal to an event of the second
(`common_factor_iff`), and disjoint systems have none (`trivial_of_disjoint`).

A point of the first space has an itinerary: for each open of the factor and each time, the
answer whether the point is then in that open. The itineraries of the two systems have the same
law. The joining is the relatively independent product over the space of itineraries.
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open SigmaFrame SigmaFrame.Tensor
open scoped ENNReal SigmaFrame
universe u

namespace Joinings
noncomputable section

section Itinerary
variable {X W : Type u}

/-- The answers to all questions `w` at all times. -/
def itinerary (T : Equiv.Perm X) (U : W → Set X) (x : X) (i : ℤ × W) : Bool :=
  letI := Classical.propDecidable
  decide ((T ^ i.1) x ∈ U i.2)

theorem itinerary_eq_true {T : Equiv.Perm X} {U : W → Set X} {x : X} {i : ℤ × W} :
    itinerary T U x i = true ↔ (T ^ i.1) x ∈ U i.2 := by
  simp [itinerary]

/-- Start all answers one step later. -/
def later : (ℤ × W → Bool) ≃ᵐ (ℤ × W → Bool) where
  toFun z i := z (i.1 + 1, i.2)
  invFun z i := z (i.1 - 1, i.2)
  left_inv z := funext fun i => by simp
  right_inv z := funext fun i => by simp
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

theorem itinerary_step (T : Equiv.Perm X) (U : W → Set X) (x : X) :
    itinerary T U (T x) = later (itinerary T U x) := by
  funext i
  rw [Bool.eq_iff_iff]
  change _ ↔ itinerary T U x (i.1 + 1, i.2) = true
  rw [itinerary_eq_true, itinerary_eq_true, zpow_add_one, Equiv.Perm.mul_apply]

theorem measurable_itinerary [MeasurableSpace X] {T : Equiv.Perm X} (mT : Measurable T)
    (mT' : Measurable T.symm) {U : W → Set X} (mU : ∀ w, MeasurableSet (U w)) :
    Measurable (itinerary T U) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have : (fun x => itinerary T U x i) ⁻¹' {true} = (T ^ i.1 : Equiv.Perm X) ⁻¹' U i.2 := by
    ext x; exact itinerary_eq_true
  rw [this]
  exact MarkovChain.measurable_zpow T mT mT' i.1 (mU i.2)

/-- Two laws of answers are equal if any finitely many answers are positive with the same
probability. -/
theorem answers_ext {I : Type*} {k l : Measure (I → Bool)} [IsFiniteMeasure k]
    (h : ∀ F : Finset I, k {z | ∀ i ∈ F, z i = true} = l {z | ∀ i ∈ F, z i = true}) : k = l := by
  classical
  let C : Set (Set (I → Bool)) := Set.range fun F : Finset I => {z | ∀ i ∈ F, z i = true}
  have gen : (MeasurableSpace.pi : MeasurableSpace (I → Bool)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [← measurable_iff_comap_le]
      refine @measurable_to_bool _ (MeasurableSpace.generateFrom C) _ ?_
      refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, ?_⟩
      ext z; simp
    · rintro _ ⟨F, rfl⟩
      have : {z : I → Bool | ∀ i ∈ F, z i = true} = ⋂ i ∈ F, (fun z => z i) ⁻¹' {true} := by
        ext z; simp
      change MeasurableSet {z : I → Bool | ∀ i ∈ F, z i = true}
      rw [this]
      exact F.measurableSet_biInter fun i _ => measurable_pi_apply i (measurableSet_singleton _)
  refine ext_of_generate_finite C gen ?_ ?_ ?_
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
    refine ⟨F ∪ G, ?_⟩
    ext z
    simp only [Finset.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  · rintro _ ⟨F, rfl⟩
    exact h F
  · simpa using h ∅

end Itinerary

section Law
variable {X W : Type u} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X]
  [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsProbabilityMeasure m] [SigmaFrame W]

/-- The random system of a homeomorphism that preserves a measure. -/
abbrev randomStep (T : X ≃ₜ X) (pT : MeasurePreserving T m m) :
    (Random.ran (ofMeasure m)).Quotient →σ (Random.ran (ofMeasure m)).Quotient :=
  Random.mapReports RegularFitted.isFitted_opens RegularFitted.isFitted_opens
    (comapHom (T : C(X, X))) (measurePreserving_iff (f := (T : C(X, X))).mp pT)

/-- The law on the random space. -/
abbrev randomLaw (m : Measure X) [IsProbabilityMeasure m] :
    SigmaValuation (Random.ran (ofMeasure m)).Quotient :=
  Random.quotientValuation (ofMeasure m) RegularFitted.isFitted_opens

/-- The law of the itineraries is determined by the law of the factor. -/
theorem itinerary_law (T : X ≃ₜ X) (pT : MeasurePreserving T m m)
    {p : W →σ (Random.ran (ofMeasure m)).Quotient} {r : W →σ W}
    (step : ∀ w, p (r w) = randomStep T pT (p w)) {U : W → Opens X}
    (hU : ∀ w, SigmaSublocale.Quotient.mk _ (U w) = p w) (F : Finset (ℤ × W)) :
    m (itinerary T.toEquiv (fun w => (U w : Set X)) ⁻¹' {z | ∀ i ∈ F, z i = true}) =
      randomLaw m (p (F.inf fun i =>
        r^[(i.1 + (F.sup fun i => i.1.natAbs : ℕ)).toNat] i.2)) := by
  set N : ℕ := F.sup fun i => i.1.natAbs
  let k (i : ℤ × W) : ℕ := (i.1 + N).toNat
  have hk {i} (hi : i ∈ F) : ((k i : ℕ) : ℤ) = i.1 + N := by
    have : i.1.natAbs ≤ N := Finset.le_sup (f := fun i : ℤ × W => i.1.natAbs) hi
    exact Int.toNat_of_nonneg (by omega)
  let c : Opens X →σ Opens X := comapHom (T : C(X, X))
  have hc (j : ℕ) (V : Opens X) (x : X) : x ∈ c^[j] V ↔ T^[j] x ∈ V := by
    induction j generalizing x with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact ih (T x)
  have rep (j : ℕ) (w : W) : SigmaSublocale.Quotient.mk (Random.ran (ofMeasure m)) (c^[j] (U w)) =
      p (r^[j] w) := by
    induction j with
    | zero => exact hU w
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ← ih]
      rfl
  have eq : randomLaw m (p (F.inf fun i => r^[k i] i.2)) =
      ofMeasure m (F.inf fun i => c^[k i] (U i.2)) := by
    rw [map_finset_inf]
    have : F.inf (p ∘ fun i => r^[k i] i.2) =
        SigmaSublocale.Quotient.mkHom (Random.ran (ofMeasure m))
          (F.inf fun i => c^[k i] (U i.2)) := by
      rw [map_finset_inf]
      exact congrArg F.inf (funext fun i => (rep _ _).symm)
    rw [this]; rfl
  refine Eq.trans ?_ eq.symm
  have pN : MeasurePreserving T^[N] m m := pT.iterate N
  have mI : MeasurableSet
      (itinerary T.toEquiv (fun w => (U w : Set X)) ⁻¹' {z | ∀ i ∈ F, z i = true}) := by
    have : {z : ℤ × W → Bool | ∀ i ∈ F, z i = true} = ⋂ i ∈ F, (fun z => z i) ⁻¹' {true} := by
      ext z; simp
    rw [this]
    exact measurable_itinerary T.continuous.measurable T.symm.continuous.measurable
      (fun w => (U w).isOpen.measurableSet)
      (F.measurableSet_biInter fun i _ => measurable_pi_apply i (measurableSet_singleton _))
  rw [← pN.measure_preimage mI.nullMeasurableSet]
  change m _ = m ((F.inf fun i => c^[k i] (U i.2) : Opens X) : Set X)
  congr 1
  ext x
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.iInf_eq_iInter, Set.mem_iInter,
    itinerary_eq_true]
  refine forall₂_congr fun i hi => ?_
  refine Iff.trans (iff_of_eq (congrArg (· ∈ (U i.2 : Set X)) ?_)) (hc _ _ x).symm
  change (T.toEquiv ^ i.1) (T.toEquiv^[N] x) = T.toEquiv^[k i] x
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← zpow_natCast,
    ← Equiv.Perm.mul_apply, ← zpow_add, hk hi]

end Law

section Main
variable {X Y : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {m : Measure X} [IsProbabilityMeasure m] {n : Measure Y} [IsProbabilityMeasure n]
  {T : X ≃ₜ X} {S : Y ≃ₜ Y} (pT : MeasurePreserving T m m) (pS : MeasurePreserving S n n)

/-- A common factor of the two random systems. -/
abbrev RandomFactor (W : Type u) [SigmaFrame W] :=
  CommonFactor W (randomLaw m) (randomLaw n) (randomStep T pT) (randomStep S pS)

/-- A joining of the two random systems. -/
abbrev IsRandomJoining (σ : SigmaValuation (RandomProduct (ofMeasure m) (ofMeasure n))) : Prop :=
  IsJoining (randomLaw m) (randomLaw n) (randomStep T pT) (randomStep S pS) σ

/-- An invariant measure with the right marginals is a joining of the random systems. -/
theorem exists_random_joining {ρ : Measure (X × Y)}
    (left : ∀ A : Set X, MeasurableSet A → ρ (A ×ˢ Set.univ) = m A)
    (right : ∀ B : Set Y, MeasurableSet B → ρ (Set.univ ×ˢ B) = n B)
    (inv : MeasurePreserving (Prod.map T S) ρ ρ) :
    ∃ σ, IsRandomJoining pT pS σ ∧ ∀ (U : Opens X) (V : Opens Y),
      σ (tmul (SigmaSublocale.Quotient.mk _ U) (SigmaSublocale.Quotient.mk _ V)) = ρ (U ×ˢ V) := by
  have fin : IsFiniteMeasure ρ := ⟨by
    rw [← Set.univ_prod_univ, left _ .univ]; exact measure_lt_top _ _⟩
  have val (U : Opens X) (V : Opens Y) :
      (ofMeasure ρ).map spatial (tmul U V) = ρ ((U : Set X) ×ˢ (V : Set Y)) := by
    rw [map_apply]
    exact congrArg ρ (spatial_rect U V)
  have j : IsJoining (ofMeasure m) (ofMeasure n) (comapHom (T : C(X, X))) (comapHom (S : C(Y, Y)))
      ((ofMeasure ρ).map spatial) := by
    refine ⟨fun U => ?_, fun V => ?_, fun W => ?_⟩
    · have k := (val U ⊤).trans (left U U.isOpen.measurableSet)
      rwa [tmul_def, map_top, inf_top_eq] at k
    · have k := (val ⊤ V).trans (right V V.isOpen.measurableSet)
      rwa [tmul_def, map_top, top_inf_eq] at k
    · rw [map_apply, map_apply, spatial_onFactors]
      exact measurePreserving_iff (f := (T : C(X, X)).prodMap (S : C(Y, Y))).mp inv _
  have fx : IsFitted (Opens X) := RegularFitted.isFitted_opens
  have fy : IsFitted (Opens Y) := RegularFitted.isFitted_opens
  obtain ⟨σ, hσ⟩ := exists_random fx fy j
  have hl (U : Opens X) : incl (ofMeasure m) (ofMeasure n) (inl U) =
      inl (SigmaSublocale.Quotient.mk _ U) := onFactors_inl _ _ _
  have hr (V : Opens Y) : incl (ofMeasure m) (ofMeasure n) (inr V) =
      inr (SigmaSublocale.Quotient.mk _ V) := onFactors_inr _ _ _
  refine ⟨σ, ⟨fun u => ?_, fun v => ?_, fun w => ?_⟩, fun U V => ?_⟩
  · induction u using SigmaSublocale.Quotient.inductionOn with
    | _ u => rw [← hl, hσ, j.left]; rfl
  · induction v using SigmaSublocale.Quotient.inductionOn with
    | _ v => rw [← hr, hσ, j.right]; rfl
  · obtain ⟨w, rfl⟩ := incl_surjective w
    have k := randomPair_incl fx fy (measurePreserving_iff (f := (T : C(X, X))).mp pT)
      (measurePreserving_iff (f := (S : C(Y, Y))).mp pS) w
    exact (congrArg σ k).trans ((hσ _).trans ((j.inv w).trans (hσ w).symm))
  · rw [tmul_def, ← hl, ← hr, ← map_inf, hσ]
    exact val U V

/-- **The fibre product of a common factor carries a zigzag joining**: a joining for which
three steps back and forth have the same law as one. -/
theorem exists_zigzag_on_fibre [Nonempty X] [Nonempty Y] {W : Type u} [SigmaFrame W]
    (c : RandomFactor pT pS W) :
    ∃ (ρ : Measure (X × Y)) (_ : IsProbabilityMeasure ρ), IsZigzag ρ ∧ ρ.map Prod.fst = m ∧
      ρ.map Prod.snd = n ∧ MeasurePreserving (Prod.map T S) ρ ρ ∧
      ∃ σ, IsRandomJoining pT pS σ ∧ (∀ (U : Opens X) (V : Opens Y),
        σ (tmul (SigmaSublocale.Quotient.mk _ U) (SigmaSublocale.Quotient.mk _ V)) = ρ (U ×ˢ V)) ∧
      Random.ran σ ≤ fibre c.left c.right := by
  have repX (w : W) : ∃ U : Opens X, SigmaSublocale.Quotient.mk _ U = c.left w :=
    mkHom_surjective _ _
  have repY (w : W) : ∃ V : Opens Y, SigmaSublocale.Quotient.mk _ V = c.right w :=
    mkHom_surjective _ _
  choose U hU using repX
  choose V hV using repY
  let p := itinerary T.toEquiv fun w => (U w : Set X)
  let q := itinerary S.toEquiv fun w => (V w : Set Y)
  have mp : Measurable p := measurable_itinerary T.continuous.measurable
    T.symm.continuous.measurable fun w => (U w).isOpen.measurableSet
  have mq : Measurable q := measurable_itinerary S.continuous.measurable
    S.symm.continuous.measurable fun w => (V w).isOpen.measurableSet
  have same : m.map p = n.map q := by
    have := Measure.isFiniteMeasure_map m p
    refine answers_ext fun F => ?_
    have mF : MeasurableSet {z : ℤ × W → Bool | ∀ i ∈ F, z i = true} := by
      have : {z : ℤ × W → Bool | ∀ i ∈ F, z i = true} = ⋂ i ∈ F, (fun z => z i) ⁻¹' {true} := by
        ext z; simp
      rw [this]
      exact F.measurableSet_biInter fun i _ => measurable_pi_apply i (measurableSet_singleton _)
    rw [Measure.map_apply mp mF, Measure.map_apply mq mF, itinerary_law T pT c.left_step hU,
      itinerary_law S pS c.right_step hV, c.same]
  have inv := measurePreserving_relProd mp mq same pT pS later
    (.of_forall (itinerary_step _ _)) (.of_forall (itinerary_step _ _))
  obtain ⟨σ, j, hσ⟩ := exists_random_joining pT pS
    (fun A mA => fst_relProd (n := n) (q := q) mp mA) (fun B mB => snd_relProd mq same mB) inv
  have prob := isProbabilityMeasure_relProd (m := m) (n := n) (q := q) mp
  refine ⟨relProd m n p q, prob, isZigzag_relProd mp mq same, map_fst_relProd mp,
    map_snd_relProd mq same, inv, σ, j, hσ, le_fibre_iff.mpr fun w => ?_⟩
  have fx := LocaleLean.Integration.Conditioning.fitted_quotient
    (RegularFitted.isFitted_opens (X := X)) (Random.ran (ofMeasure m))
  have fy := LocaleLean.Integration.Conditioning.fitted_quotient
    (RegularFitted.isFitted_opens (X := Y)) (Random.ran (ofMeasure n))
  let A : Set (ℤ × W → Bool) := {z | z (0, w) = true}
  have mA : MeasurableSet A :=
    (measurable_pi_apply (0, w) : Measurable fun z : ℤ × W → Bool => z (0, w))
      (measurableSet_singleton true)
  have pA : p ⁻¹' A = U w := by ext x; exact itinerary_eq_true
  have qA : q ⁻¹' A = V w := by ext x; exact itinerary_eq_true
  have hX : relProd m n p q ((U w : Set X) ×ˢ (V w : Set Y)) = m (U w) := by
    have h0 := relProd_apart (m := m) (n := n) mp mq same mA
    rw [pA, Set.preimage_compl, qA] at h0
    rw [← fst_relProd (n := n) (q := q) mp (U w).isOpen.measurableSet,
      ← Set.union_compl_self (V w : Set Y), Set.prod_union]
    exact le_antisymm (measure_mono Set.subset_union_left)
      ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  have hY : relProd m n p q ((U w : Set X) ×ˢ (V w : Set Y)) = n (V w) := by
    have h0 := relProd_apart' (m := m) (n := n) mp mq same mA
    rw [Set.preimage_compl, pA, qA] at h0
    rw [← snd_relProd (m := m) (p := p) mq same (V w).isOpen.measurableSet,
      ← Set.union_compl_self (U w : Set X), Set.union_prod]
    exact le_antisymm (measure_mono Set.subset_union_left)
      ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  rw [j.rel_iff fx fy, ← hU, ← hV, hσ]
  exact ⟨hX.symm, hY.symm⟩

/-- **The fibre product of a common factor carries a joining.** -/
theorem exists_joining_on_fibre {W : Type u} [SigmaFrame W] (c : RandomFactor pT pS W) :
    ∃ σ, IsRandomJoining pT pS σ ∧ Random.ran σ ≤ fibre c.left c.right := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure m
  have : Nonempty Y := nonempty_of_isProbabilityMeasure n
  obtain ⟨_, _, _, _, _, _, σ, j, _, le⟩ := exists_zigzag_on_fibre pT pS c
  exact ⟨σ, j, le⟩

/-- **Two systems have a nontrivial common factor exactly when some joining identifies an event
of the first system with an event of the second**, not counting null and full events. -/
theorem common_factor_iff :
    (∃ (W : Type u) (_ : SigmaFrame W) (c : RandomFactor pT pS W) (w : W),
      randomLaw m (c.left w) ≠ 0 ∧ randomLaw m (c.left w) ≠ 1) ↔
    ∃ σ, IsRandomJoining pT pS σ ∧ ∃ a b, (Random.ran σ).rel (inl a) (inr b) ∧
      randomLaw m a ≠ 0 ∧ randomLaw m a ≠ 1 := by
  constructor
  · rintro ⟨W, _, c, w, h⟩
    obtain ⟨σ, j, le⟩ := exists_joining_on_fibre pT pS c
    exact ⟨σ, j, _, _, le_fibre_iff.mp le w, h⟩
  · rintro ⟨σ, j, a, b, r, h⟩
    have fx := LocaleLean.Integration.Conditioning.fitted_quotient
      (RegularFitted.isFitted_opens (X := X)) (Random.ran (ofMeasure m))
    have fy := LocaleLean.Integration.Conditioning.fitted_quotient
      (RegularFitted.isFitted_opens (X := Y)) (Random.ran (ofMeasure n))
    have := j.finite
    refine ⟨Agreement (Random.ran σ), inferInstance,
      Agreement.commonFactor fx fy j le_rfl ?_, ⟨(a, b), r⟩, h⟩
    exact Random.ran_stable (Tensor.isFitted fx fy) j.inv

/-- **Disjoint systems have no nontrivial common factor.** -/
theorem trivial_of_disjoint (dis : AreDisjoint (ofMeasure m) (ofMeasure n)
    (comapHom (T : C(X, X))) (comapHom (S : C(Y, Y))))
    {W : Type u} [SigmaFrame W] (c : RandomFactor pT pS W) (w : W) :
    randomLaw m (c.left w) = 0 ∨ randomLaw m (c.left w) = 1 := by
  obtain ⟨σ, j, le⟩ := exists_joining_on_fibre pT pS c
  by_contra h
  rw [not_or] at h
  exact c.not_disjoint
    (LocaleLean.Integration.Conditioning.fitted_quotient RegularFitted.isFitted_opens _)
    (LocaleLean.Integration.Conditioning.fitted_quotient RegularFitted.isFitted_opens _)
    j le h.1 h.2 (disjoint_random _ _ _ _ dis)

end Main
end
end Joinings
