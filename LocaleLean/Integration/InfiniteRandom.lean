/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningFitted
import LocaleLean.Measure.InfiniteExit
import LocaleLean.Point

/-! # The random space of an infinite measure

Let a valuation be exhausted by opens of finite measure. Opens up to measure
zero form a σ-frame with a faithful valuation of the same total mass, which may
be infinite. Maps that respect full opens descend to it, and so does the exit
condition (`exits_descend`). Every stable sublocale of the random space is then
null or everything, and every nonempty one is dense.

For Lebesgue measure on Euclidean space of positive dimension the random space
has no points (`random_no_points`). Any countable dense set of translations that
is closed under addition acts on it with the two properties above
(`Euclidean.random_zero_one`, `Euclidean.random_dense`).
-/

open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration

namespace SigmaValuation
variable {X ι : Type*} [SigmaFrame X] {μ : SigmaValuation X} {a : ι → X →σ X}

/-- The valuation is exhausted by opens of finite measure. -/
def Exhausted (μ : SigmaValuation X) : Prop :=
  ∃ V : ℕ → X, Monotone V ∧ (∀ n, μ (V n) ≠ ⊤) ∧ σSup V = ⊤

/-- For an exhausted valuation, locally null means null. -/
theorem Exhausted.locallyNull_iff (ex : Exhausted μ) {Z : SigmaSublocale X} :
    LocallyNull μ Z ↔ μ.outerSub Z = 0 := by
  refine ⟨fun h => ?_, fun h _ _ => le_zero_iff.mp ((outerSub_mono μ inf_le_left).trans h.le)⟩
  obtain ⟨V, mono, fin, cover⟩ := ex
  have e : Z = σSup fun n => Z ⊓ openSub (V n) := by
    refine Eq.trans ?_ ((inf_openSub_σSup Z V).trans (iSup_eq_sSup _))
    rw [cover, openSub_top, inf_top_eq]
  rw [e, outerSub_σcontinuous _ fun m n l => inf_le_inf_left _ (openSub_mono (mono l))]
  simp [h _ (fin _)]

theorem Exhausted.eq_iSup (ex : Exhausted μ) {u v : X}
    (h : ∀ V, μ V ≠ ⊤ → μ (V ⊓ u) = μ (V ⊓ v)) : μ u = μ v := by
  obtain ⟨V, mono, fin, cover⟩ := ex
  have key (w : X) : μ w = ⨆ n, μ (V n ⊓ w) := by
    have e : w = σSup fun n => V n ⊓ w := by
      rw [← SigmaFrame.σSup_inf_eq, cover, top_inf_eq]
    conv_lhs => rw [e]
    exact μ.σcontinuous fun m n l => inf_le_inf_right _ (mono l)
  rw [key u, key v]
  exact iSup_congr fun n => h _ (fin n)

/-- The random part identifies opens that agree inside every open of finite measure. -/
theorem measure_inf_eq_of_rel (fit : IsFitted X) {u v : X} (h : (randomPart μ).rel u v)
    {V : X} (fin : μ V ≠ ⊤) : μ (V ⊓ u) = μ (V ⊓ v) := by
  have := restrict_isFiniteValuation μ V fin
  exact Random.measure_eq_of_ran_rel (μ.restrict V) fit (h _ ⟨V, fin, rfl⟩)

/-- An open is full exactly when its closed complement is locally null. -/
theorem isFull_iff_locallyNull (fit : IsFitted X) {W : X} :
    IsFull μ W ↔ LocallyNull μ (closedSub W) := by
  have split (V : X) : μ (V ⊓ W) + μ.outerSub (closedSub W ⊓ openSub V) = μ V := by
    have e := outerSub_modular μ fit (openSub V ⊓ openSub W) (closedSub W ⊓ openSub V)
    have c : openSub V ⊓ openSub W ⊔ closedSub W ⊓ openSub V = openSub V := by
      rw [inf_comm (closedSub W), ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]
    have d : openSub V ⊓ openSub W ⊓ (closedSub W ⊓ openSub V) = ⊥ := bot_unique
      ((inf_le_inf inf_le_right inf_le_left).trans (openSub_inf_closedSub_eq_bot W).le)
    rwa [c, d, outerSub_bot, add_zero, ← openSub_inf, outerSub_openSub, outerSub_openSub] at e
  refine forall₂_congr fun V fin => ⟨fun h => ?_, fun h => ?_⟩
  · have k := split V
    rw [h] at k
    exact (ENNReal.add_right_inj fin).mp (k.trans (add_zero _).symm)
  · rw [← split V, h, add_zero]

/-- **On a faithful space, leaving every open makes every nonempty stable
sublocale dense.** The valuation may be infinite. -/
theorem isDense_of_exits [Countable ι] (fit : IsFitted X) (act : IsActing a)
    (faith : randomPart μ = ⊤) (ex : Exits μ a) {Z : SigmaSublocale X} (st : Stable a Z)
    (ne : Z ≠ ⊥) : IsDense Z := by
  refine (covers_iff act).mp (fun U => covers_of_trivial act fun W sW nW => ?_) Z st ne
  rcases (exits_iff fit act).mp ex _ (stable_closedSub.mpr sW) with h | h
  · have full : IsFull μ W := (isFull_iff_locallyNull fit).mpr h
    have k := (randomPart_le_openSub μ fit).mpr full
    rw [faith] at k
    exact ((le_open_iff_top_rel _ _).mp k).symm
  · rw [faith] at h
    refine (nW ?_).elim
    have k : (⊥ : X) = W := h _ _ (show (closedSub W).rel ⊥ W by
      change ⊥ ⊔ W = W ⊔ W
      rw [bot_sup_eq, sup_idem])
    exact k.symm

/-! ### The random space -/

section Space
variable (fit : IsFitted X) (ex : Exhausted μ)

variable (μ) in
/-- Opens up to local measure zero. -/
abbrev RandomSpace := (randomPart μ).Quotient

/-- The valuation of the random space. -/
noncomputable def randomLaw : SigmaValuation (RandomSpace μ) :=
  μ.descend (randomPart μ) fun _ _ h => ex.eq_iSup fun _ fin => measure_inf_eq_of_rel fit h fin

theorem randomLaw_mk (u : X) :
    randomLaw fit ex (SigmaSublocale.Quotient.mk (randomPart μ) u) = μ u := rfl

theorem randomLaw_exhausted : Exhausted (randomLaw fit ex) := by
  obtain ⟨V, mono, fin, cover⟩ := id ex
  refine ⟨fun n => SigmaSublocale.Quotient.mkHom (randomPart μ) (V n),
    fun _ _ h => (SigmaSublocale.Quotient.mkHom (randomPart μ)).monotone (mono h), fin, ?_⟩
  rw [← SigmaFrameHom.map_σSup, cover, SigmaFrameHom.map_top]

theorem isFull_mk {u : X} :
    IsFull (randomLaw fit ex) (SigmaSublocale.Quotient.mk (randomPart μ) u) ↔ IsFull μ u := by
  refine ⟨fun h V => h (SigmaSublocale.Quotient.mk _ V), fun h V => ?_⟩
  induction V using SigmaSublocale.Quotient.inductionOn
  exact h _

/-- The law of the random space is faithful. -/
theorem randomLaw_faithful : randomPart (randomLaw fit ex) = ⊤ := by
  refine top_unique (Conditioning.fitted_quotient fit _ _ _ fun U hU => ?_)
  have k := (randomPart_le_openSub _ (Conditioning.fitted_quotient fit _)).mp hU
  induction U using SigmaSublocale.Quotient.inductionOn
  rename_i u
  have l := (randomPart_le_openSub μ fit).mpr ((isFull_mk fit ex).mp k)
  have e : SigmaSublocale.Quotient.mk (randomPart μ) ⊤ =
      SigmaSublocale.Quotient.mk (randomPart μ) u :=
    SigmaSublocale.Quotient.mk_eq_mk.mpr ((le_open_iff_top_rel _ _).mp l)
  rw [← e]
  exact openSub_top.ge

variable (resp : ∀ i, randomPart μ ≤ pullback (a i) (randomPart μ))

/-- Maps that respect the random part act on the random space. -/
noncomputable def randomMaps (i : ι) : RandomSpace μ →σ RandomSpace μ :=
  SigmaSublocale.Quotient.descend ((SigmaSublocale.Quotient.mkHom (randomPart μ)).comp (a i))
    fun h =>
    SigmaSublocale.Quotient.mk_eq_mk.mpr (resp i _ _ (pullback_of_rel (a i) h))

theorem randomMaps_acting (act : IsActing a) : IsActing (randomMaps resp) := by
  refine ⟨act.one.imp fun i h u => ?_, fun i j => (act.comp i j).imp fun k h u => ?_⟩ <;>
    induction u using SigmaSublocale.Quotient.inductionOn <;>
    exact congrArg (SigmaSublocale.Quotient.mk _) (h _)

/-- The exit condition does not change on the random space. -/
theorem exits_descend : Exits (randomLaw fit ex) (randomMaps resp) ↔ Exits μ a := by
  have inf (u : X) (s : Finset ι) :
      (s.inf fun i => randomMaps resp i (SigmaSublocale.Quotient.mk (randomPart μ) u)) =
        SigmaSublocale.Quotient.mkHom (randomPart μ) (s.inf fun i => a i u) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty, Finset.inf_empty, SigmaFrameHom.map_top]
    | insert i s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, SigmaFrameHom.map_inf, ih]
      rfl
  constructor
  · intro h u nf V fin
    have k := h (SigmaSublocale.Quotient.mk _ u) ((isFull_mk fit ex).not.mpr nf)
      (SigmaSublocale.Quotient.mk _ V) fin
    simp only [inf] at k
    exact k
  · intro h u nf V fin
    induction u using SigmaSublocale.Quotient.inductionOn
    induction V using SigmaSublocale.Quotient.inductionOn
    simp only [inf]
    exact h _ ((isFull_mk fit ex).not.mp nf) _ fin

/-- **On the random space a stable sublocale is null or everything.** -/
theorem random_zero_one (act : IsActing a) (leave : Exits μ a)
    {Z : SigmaSublocale (RandomSpace μ)} (st : Stable (randomMaps resp) Z) :
    (randomLaw fit ex).outerSub Z = 0 ∨ Z = ⊤ := by
  have k := (exits_iff (Conditioning.fitted_quotient fit _) (randomMaps_acting resp act)).mp
    ((exits_descend fit ex resp).mpr leave) Z st
  rw [(randomLaw_exhausted fit ex).locallyNull_iff, randomLaw_faithful, top_le_iff] at k
  exact k

include fit ex in
/-- **On the random space a nonempty stable sublocale is dense.** -/
theorem random_dense [Countable ι] (act : IsActing a) (leave : Exits μ a)
    {Z : SigmaSublocale (RandomSpace μ)} (st : Stable (randomMaps resp) Z) (ne : Z ≠ ⊥) :
    IsDense Z :=
  isDense_of_exits (Conditioning.fitted_quotient fit _) (randomMaps_acting resp act)
    (randomLaw_faithful fit ex) ((exits_descend fit ex resp).mpr leave) st ne

end Space

/-! ### Measures on spaces -/

open TopologicalSpace MeasureTheory

section Points
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (m : Measure X)
  [SecondCountableTopology X]

theorem exhausted_ofMeasure [IsLocallyFiniteMeasure m] : Exhausted (ofMeasure m) :=
  exists_open_exhaustion m

omit [MeasurableSpace X] [BorelSpace X] in
/-- A point of the frame of opens misses the complement of some actual point. -/
theorem exists_point_of_hom [T2Space X] (q : Point (Opens X)) :
    ∃ x : X, ∀ U : Opens X, x ∉ U → ¬ q U := by
  classical
  obtain ⟨b, cb, -, hb⟩ := exists_countable_basis X
  have : Countable b := cb.to_subtype
  let D (B : b) : Opens X := if q ⟨B, hb.isOpen B.2⟩ then ⊥ else ⟨B, hb.isOpen B.2⟩
  have nD (B : b) : ¬ q (D B) := by
    dsimp only [D]
    split
    · rw [q.map_bot]; exact id
    · assumption
  have inside (U : Opens X) (hU : ¬ q U) {x : X} (hx : x ∈ U) : ∃ B, x ∈ D B := by
    obtain ⟨B, hB, xB, sub⟩ := hb.exists_subset_of_mem_open hx U.isOpen
    refine ⟨⟨B, hB⟩, ?_⟩
    have no : ¬ q ⟨B, hb.isOpen hB⟩ := fun h => hU (q.monotone (show _ ≤ U from sub) h)
    dsimp only [D]
    rw [ite_eq_right no]
    exact xB
  have cover : ∃ x, ∀ B, x ∉ D B := by
    by_contra! all
    have : Nonempty b := by
      by_contra e
      have em : IsEmpty X := ⟨fun x => e ⟨(all x).choose⟩⟩
      have t : (⊤ : Opens X) = ⊥ := Opens.ext (Set.ext fun x => (em.false x).elim)
      have k : q ⊤ := by rw [q.map_top]; trivial
      rw [t, q.map_bot] at k
      exact k
    obtain ⟨s, onto⟩ := exists_surjective_nat b
    have t : σSup (fun n => D (s n)) = ⊤ := Opens.ext (Set.ext fun x => by
      refine iff_of_true (mem_σSup.mpr ?_) trivial
      obtain ⟨B, hB⟩ := all x
      obtain ⟨n, rfl⟩ := onto B
      exact ⟨n, hB⟩)
    have k : q ⊤ := by rw [q.map_top]; trivial
    rw [← t, q.map_σSup, Point.σSup_prop_iff] at k
    obtain ⟨n, hn⟩ := k
    exact nD _ hn
  obtain ⟨x, hx⟩ := cover
  have : Nonempty b := by
    obtain ⟨B, hB, -, -⟩ := hb.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨B, hB⟩⟩
  obtain ⟨s, onto⟩ := exists_surjective_nat b
  refine ⟨x, fun U xU hq => ?_⟩
  have le : U ≤ σSup fun n => D (s n) := fun y hy => by
    obtain ⟨A, B, oA, oB, xA, yB, dis⟩ := t2_separation (show x ≠ y from fun e => xU (e ▸ hy))
    have qA : q ⟨A, oA⟩ := by
      by_contra no
      obtain ⟨C, hC⟩ := inside _ no xA
      exact hx C hC
    have qB : ¬ q ⟨B, oB⟩ := fun h => by
      have k : q (⟨A, oA⟩ ⊓ ⟨B, oB⟩) := by rw [q.map_inf]; exact ⟨qA, h⟩
      rw [show (⟨A, oA⟩ ⊓ ⟨B, oB⟩ : Opens X) = ⊥ from Opens.ext dis.inter_eq, q.map_bot] at k
      exact k
    obtain ⟨C, hC⟩ := inside _ qB yB
    obtain ⟨n, rfl⟩ := onto C
    exact mem_σSup.mpr ⟨n, hC⟩
  have k := q.monotone le hq
  rw [q.map_σSup, Point.σSup_prop_iff] at k
  obtain ⟨n, hn⟩ := k
  exact nD _ hn

/-- **The random space of a measure has no points** if single points are null. -/
theorem random_no_points [T2Space X] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (fit : IsFitted (Opens X)) : IsEmpty (Point (RandomSpace (ofMeasure m))) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨x, hx⟩ := exists_point_of_hom
    (p.comp (SigmaSublocale.Quotient.mkHom (randomPart (ofMeasure m))))
  let U : Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  refine hx U (fun h => h rfl) ?_
  have full : randomPart (ofMeasure m) ≤ openSub U := by
    rw [randomPart_ofMeasure m fit, aeSub_le_openSub]
    exact measure_mono_null (fun y hy => not_not.mp hy) (measure_singleton x)
  have e : SigmaSublocale.Quotient.mk (randomPart (ofMeasure m)) ⊤ =
      SigmaSublocale.Quotient.mk (randomPart (ofMeasure m)) U :=
    SigmaSublocale.Quotient.mk_eq_mk.mpr ((le_open_iff_top_rel _ _).mp full)
  change p (SigmaSublocale.Quotient.mk _ U)
  rw [← e]
  change p ⊤
  rw [p.map_top]
  trivial

end Points
end SigmaValuation

namespace Euclidean
open TopologicalSpace MeasureTheory SigmaValuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Opens of Euclidean space up to measure zero. -/
abbrev RandomOpens := RandomSpace (ofMeasure (volume : Measure E))

variable (E) in
/-- Lebesgue measure on the random space. -/
noncomputable abbrev randomVolume : SigmaValuation (RandomOpens E) :=
  randomLaw fitted (exhausted_ofMeasure volume)

theorem randomPart_translate (P : AddSubmonoid E) (p : P) :
    randomPart (ofMeasure (volume : Measure E)) ≤
      pullback (translates P p) (randomPart (ofMeasure volume)) := by
  rw [randomPart_ofMeasure _ fitted]
  refine le_pullback_of_forall _ _ _ fun U V h => (aeSub_rel volume).mpr ?_
  have k := (measurePreserving_add_left volume (p : E)).quasiMeasurePreserving.ae
    ((aeSub_rel volume).mp h)
  exact k

/-- Translations of the random space. -/
noncomputable def randomTranslates (P : AddSubmonoid E) (p : P) : RandomOpens E →σ RandomOpens E :=
  randomMaps (randomPart_translate P) p

/-- **A region of random Euclidean space that dense translations send into
itself is null or everything.** -/
theorem random_zero_one (P : AddSubmonoid E) [Countable P] (dense : Dense (P : Set E))
    {Z : SigmaSublocale (RandomOpens E)} (st : Stable (randomTranslates P) Z) :
    (randomVolume E).outerSub Z = 0 ∨ Z = ⊤ :=
  SigmaValuation.random_zero_one fitted (exhausted_ofMeasure volume)
    (randomPart_translate P) (translates_acting P)
    (exits_of_dense P dense) st

/-- Nonempty regions of this kind are dense. -/
theorem random_dense (P : AddSubmonoid E) [Countable P] (dense : Dense (P : Set E))
    {Z : SigmaSublocale (RandomOpens E)} (st : Stable (randomTranslates P) Z) (ne : Z ≠ ⊥) :
    IsDense Z :=
  SigmaValuation.random_dense fitted (exhausted_ofMeasure volume)
    (randomPart_translate P) (translates_acting P)
    (exits_of_dense P dense) st ne

/-- Random Euclidean space has no points in positive dimension. -/
theorem random_no_points [Nontrivial E] : IsEmpty (Point (RandomOpens E)) :=
  SigmaValuation.random_no_points volume fitted

/-- Its total measure is infinite. -/
theorem randomVolume_top [Nontrivial E] : randomVolume E ⊤ = ⊤ :=
  measure_univ_of_isAddLeftInvariant (volume : Measure E)

end Euclidean
