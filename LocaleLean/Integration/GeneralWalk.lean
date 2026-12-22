/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomWalk
import LocaleLean.Measure.GeneralChain

/-! # Random chains on uncountable spaces of states

Let a chain move on a second countable metrizable space `S` with a locally finite
measure `π`, and suppose that one step does not lead from almost every state into a
null set. On the random space of samples and states there are two properties of
the regions that the chain sends into themselves.

* Every such region is null or everything exactly when every **measurable** set of
  states of positive measure is almost surely visited from almost every state
  (`zero_one_iff_visitsAE`).
* Every such nonempty region is dense exactly when every **open** set of states of
  positive measure is almost surely visited (`minimal_iff_visits_open`).

For countably many states, all counted, there is no difference.
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace MarkovChain
noncomputable section

/-- A locally finite measure on a second countable metrizable space is outer regular. -/
theorem outerRegular_of_locallyFinite {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] : μ.OuterRegular := by
  obtain ⟨V, -, fin, cover⟩ := exists_open_exhaustion μ
  refine Measure.OuterRegular.of_restrict (s := fun n => (V n : Set X)) (fun n => ?_)
    (fun n => (V n).isOpen) fun x _ => ?_
  · have : IsFiniteMeasure (μ.restrict (V n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (fin n)⟩
    have : Measure.WeaklyRegular (μ.restrict (V n)) := inferInstance
    infer_instance
  · have k : x ∈ σSup V := by rw [cover]; trivial
    exact Set.mem_iUnion.mpr (mem_σSup.mp k)

variable {α S : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
  (m : Measure α) [IsProbabilityMeasure m]
  [TopologicalSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]
  [MeasurableSpace S] [BorelSpace S] (π : Measure S) [IsLocallyFiniteMeasure π]
  {φ : α → S → S} (cφ : Continuous fun p : α × S => φ p.1 p.2)

omit [SecondCountableTopology α] [PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology S] [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S] in
include cφ in
theorem continuous_chain' : Continuous (chain φ) := by
  have k : Continuous fun z : (ℕ → α) × S => (z.1 0, z.2) :=
    ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  exact (continuous_pi fun n => (continuous_apply (n + 1)).comp continuous_fst).prodMk
    (cφ.comp k)

/-- The chain as a continuous map. -/
def chainMap' : C((ℕ → α) × S, (ℕ → α) × S) := ⟨chain φ, continuous_chain' cφ⟩

instance : IsLocallyFiniteMeasure (stateMeasure m π) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨U, hU, fin⟩ := π.finiteAt_nhds z.2
  refine ⟨Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, ?_⟩
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact fin

instance : (stateMeasure m π).OuterRegular := outerRegular_of_locallyFinite _

omit [MeasurableSpace α] [BorelSpace α] [MeasurableSpace S] [BorelSpace S] in
theorem fitted' : IsFitted (Opens ((ℕ → α) × S)) := RegularFitted.isFitted_opens

theorem exits_iff_trivialAE :
    Exits (ofMeasure (stateMeasure m π)) (iterates (comapHom (chainMap' cφ))) ↔
      TrivialAE m π φ := by
  rw [exits_iff_sets _ fitted' (iterates_acting _) (mem_iterates (chainMap' cφ))]
  exact forall₂_congr fun Z _ => imp_congr
    ⟨fun h => h 1, fun h n => h.iterate n⟩ Iff.rfl

variable (ns : Nonsingular m π φ)

include ns in
/-- **The exit condition is recurrence** for sets of positive measure. -/
theorem exits_iff_visitsAE :
    Exits (ofMeasure (stateMeasure m π)) (iterates (comapHom (chainMap' cφ))) ↔
      VisitsAE m π φ :=
  (exits_iff_trivialAE m π cφ).trans (trivialAE_iff_visitsAE cφ.measurable ns)

include ns in
/-- **The exit condition in terms of functions on the states.** -/
theorem exits_iff_liouvilleAE :
    Exits (ofMeasure (stateMeasure m π)) (iterates (comapHom (chainMap' cφ))) ↔
      LiouvilleAE m π φ :=
  (exits_iff_trivialAE m π cφ).trans (trivialAE_iff_liouvilleAE cφ.measurable ns)

include ns in
theorem randomPart_states (n : ℕ) : randomPart (ofMeasure (stateMeasure m π)) ≤
    pullback (iterates (comapHom (chainMap' cφ)) n)
      (randomPart (ofMeasure (stateMeasure m π))) := by
  rw [randomPart_ofMeasure _ fitted']
  refine le_pullback_of_forall _ _ _ fun U V h => (aeSub_rel _).mpr ?_
  have k := ((quasi' cφ.measurable ns).iterate n).ae ((aeSub_rel _).mp h)
  refine k.mono fun z hz => ?_
  exact (mem_iterates (chainMap' cφ) n U z).trans
    (hz.trans (mem_iterates (chainMap' cφ) n V z).symm)

/-- Samples and states, up to measure zero. -/
abbrev RandomStates := RandomSpace (ofMeasure (stateMeasure m π))

/-- Its faithful law. -/
abbrev statesLaw : SigmaValuation (RandomStates m π) :=
  randomLaw fitted' (exhausted_ofMeasure (stateMeasure m π))

/-- The powers of the chain on the random space. -/
abbrev randomStates (n : ℕ) : RandomStates m π →σ RandomStates m π :=
  randomMaps (randomPart_states m π cφ ns) n

/-- **The zero-one law is recurrence** for sets of positive measure. -/
theorem zero_one_iff_visitsAE :
    (∀ Z : SigmaSublocale (RandomStates m π), Stable (randomStates m π cφ ns) Z →
      (statesLaw m π).outerSub Z = 0 ∨ Z = ⊤) ↔ VisitsAE m π φ := by
  rw [← exits_iff_visitsAE m π cφ ns, ← exits_descend fitted' (exhausted_ofMeasure _)
    (randomPart_states m π cφ ns),
    exits_iff (LocaleLean.Integration.Conditioning.fitted_quotient fitted' _)
      (randomMaps_acting _ (iterates_acting _))]
  simp only [(randomLaw_exhausted fitted' _).locallyNull_iff, randomLaw_faithful, top_le_iff]

/-- The random space has no points if single pairs are null. -/
theorem randomStates_no_points [T2Space α] [T2Space S] [NullSingletonClass (stateMeasure m π)] :
    IsEmpty (Point (RandomStates m π)) :=
  random_no_points (stateMeasure m π) fitted'

theorem mk_eq_top_iff {W : Opens ((ℕ → α) × S)} :
    SigmaSublocale.Quotient.mk (randomPart (ofMeasure (stateMeasure m π))) W = ⊤ ↔
      ∀ᵐ z ∂stateMeasure m π, z ∈ W := by
  refine (SigmaSublocale.Quotient.mk_eq_mk (Y := randomPart _) (b := ⊤)).trans ?_
  rw [randomPart_ofMeasure _ fitted', aeSub_rel]
  exact Filter.eventually_congr (.of_forall fun z => iff_true_right trivial)

theorem mk_eq_bot_iff {W : Opens ((ℕ → α) × S)} :
    SigmaSublocale.Quotient.mk (randomPart (ofMeasure (stateMeasure m π))) W = ⊥ ↔
      stateMeasure m π W = 0 := by
  refine (SigmaSublocale.Quotient.mk_eq_mk (Y := randomPart _) (b := ⊥)).trans ?_
  rw [randomPart_ofMeasure _ fitted', aeSub_rel, measure_eq_zero_iff_ae_notMem]
  exact Filter.eventually_congr (.of_forall fun z => iff_false_right fun h => h)

/-- Samples and states from which the open set `U` is visited. -/
def reachOpen (U : Opens S) : Opens ((ℕ → α) × S) :=
  ⟨{z | ∃ n, ((chain φ)^[n] z).2 ∈ U}, by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun n =>
      U.isOpen.preimage (continuous_snd.comp ((continuous_chain' cφ).iterate n))⟩

theorem stable_reachOpen (U : Opens S) : Stable (randomStates m π cφ ns)
    (closedSub (SigmaSublocale.Quotient.mk (randomPart (ofMeasure (stateMeasure m π)))
      (reachOpen cφ U))) := by
  refine stable_closedSub.mpr fun k => ?_
  refine (SigmaSublocale.Quotient.mkHom
    (randomPart (ofMeasure (stateMeasure m π)))).monotone fun z hz => ?_
  obtain ⟨n, hn⟩ := (mem_iterates (chainMap' cφ) k (reachOpen cφ U) z).mp hz
  exact ⟨n + k, by rwa [Function.iterate_add_apply]⟩

omit [PseudoMetrizableSpace α] [IsProbabilityMeasure m] [PseudoMetrizableSpace S]
  [BorelSpace S] [IsLocallyFiniteMeasure π] in
/-- An open set of positive measure contains a box of positive measure that
only restricts finitely many samples. -/
theorem exists_box [SFinite π] {W : Opens ((ℕ → α) × S)}
    (pos : stateMeasure m π W ≠ 0) : ∃ (k : ℕ) (A : Set (ℕ → α)) (U : Opens S),
      MeasurableSet A ∧ Past k A ∧ A ×ˢ (U : Set S) ⊆ W ∧ samples m A ≠ 0 ∧ π U ≠ 0 := by
  obtain ⟨z, hz, big⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure pos
  obtain ⟨u, v, ou, ov, zu, zv, sub⟩ := isOpen_prod_iff.mp W.isOpen z.1 z.2 hz
  obtain ⟨I, t, ht, sub'⟩ := isOpen_pi_iff.mp ou z.1 zu
  have oA : IsOpen ((I : Set ℕ).pi t) := isOpen_set_pi I.finite_toSet fun i hi => (ht i hi).1
  have le : (I : Set ℕ).pi t ×ˢ v ⊆ W := (Set.prod_mono sub' le_rfl).trans sub
  have p := big _ (mem_nhdsWithin_of_mem_nhds
    ((oA.prod ov).mem_nhds ⟨fun i hi => (ht i hi).2, zv⟩))
  rw [Measure.prod_prod] at p
  refine ⟨I.sup id + 1, _, ⟨v, ov⟩, oA.measurableSet, fun ω ω' e h i hi => ?_, le,
    left_ne_zero_of_mul p.ne', right_ne_zero_of_mul p.ne'⟩
  rw [← e i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact h i hi

/-- **The random chain is minimal exactly when every open set of positive measure is
visited.** -/
theorem minimal_iff_visits_open :
    (∀ Z : SigmaSublocale (RandomStates m π), Stable (randomStates m π cφ ns) Z → Z ≠ ⊥ →
      IsDense Z) ↔ ∀ U : Opens S, π U ≠ 0 → VisitsSet m π φ U := by
  constructor
  · intro min U pos
    let W := SigmaSublocale.Quotient.mk (randomPart (ofMeasure (stateMeasure m π)))
      (reachOpen cφ U)
    by_cases e : closedSub W = ⊥
    · have top : W = ⊤ := by
        have : (closedSub W).rel ⊥ ⊤ := by rw [e]; trivial
        have k : ⊥ ⊔ W = ⊤ ⊔ W := this
        rwa [bot_sup_eq, top_sup_eq] at k
      exact (stateMeasure_eq_zero (reachOpen cφ U).isOpen.measurableSet.compl).mp
        ((mk_eq_top_iff m π).mp top)
    · have d := min _ (stable_reachOpen m π cφ ns U) e
      have z : W = ⊥ := d.eq_bot (by
        change ⊥ ⊔ W = W ⊔ W
        rw [sup_idem, bot_sup_eq])
      have k := measure_mono_null (s := Set.univ ×ˢ (U : Set S))
        (t := (reachOpen cφ U : Set ((ℕ → α) × S))) (fun z hz => ⟨0, hz.2⟩)
        ((mk_eq_bot_iff m π).mp z)
      rw [Measure.prod_prod, measure_univ, one_mul] at k
      exact (pos k).elim
  · intro vis
    refine (covers_iff (randomMaps_acting _ (iterates_acting _))).mp fun W nW => ?_
    induction W using SigmaSublocale.Quotient.inductionOn
    rename_i W
    obtain ⟨k, A, U, mA, pA, sub, posA, posU⟩ := exists_box m π ((mk_eq_bot_iff m π).not.mp nW)
    refine ⟨id, ?_⟩
    have full : SigmaSublocale.Quotient.mk (randomPart (ofMeasure (stateMeasure m π)))
        (σSup fun n => iterates (comapHom (chainMap' cφ)) n W) = ⊤ := by
      refine (mk_eq_top_iff m π).mpr ?_
      refine measure_mono_null (t := never φ (A ×ˢ (U : Set S))) (fun z hz n q => ?_)
        (visits_box cφ.measurable ns U.isOpen.measurableSet (vis U posU) mA pA posA)
      exact hz (mem_σSup.mpr ⟨n, (mem_iterates (chainMap' cφ) n W z).mpr (sub q)⟩)
    refine Eq.trans ?_ full
    exact ((SigmaSublocale.Quotient.mkHom
      (randomPart (ofMeasure (stateMeasure m π)))).map_σSup _).symm

end
end MarkovChain
