/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InfiniteRandom
import LocaleLean.Integration.TwoErgodicLaws

/-! # Two laws that leave every open, finite or infinite

This extends `TwoErgodicLaws` in three ways. The valuations may be infinite,
as long as opens of finite measure exhaust them. Any family of maps closed
under composition is allowed. The maps need only send each random part into
itself, and not preserve the valuations.

Each valuation is assumed to satisfy the exit condition. On the random space of
the sum, a stable sublocale is null, is everything, or contains one of the two
random parts (`pair_cases`). If the two have the same null opens, every
nonempty stable sublocale is dense (`pair_dense`). The two random parts meet
exactly in that case (`randomPart_inf_ne_bot_iff`).
-/

open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice SigmaValuation LocaleLean.Integration
namespace Random
noncomputable section

variable {X ι : Type*} [SigmaFrame X] {μ ν : SigmaValuation X} {a : ι → X →σ X}

theorem Exhausted.sum (ex : Exhausted μ) (ey : Exhausted ν) : Exhausted (sumLaw μ ν) := by
  obtain ⟨V, mV, fV, cV⟩ := ex
  obtain ⟨W, mW, fW, cW⟩ := ey
  refine ⟨fun n => V n ⊓ W n, fun m n h => inf_le_inf (mV h) (mW h), fun n =>
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (fV n) (μ.mono inf_le_left),
      ne_top_of_le_ne_top (fW n) (ν.mono inf_le_right)⟩, top_unique ?_⟩
  rw [← inf_idem (⊤ : X)]
  conv_lhs => rw [← cV, SigmaFrame.σSup_inf_eq]
  refine σSup_le _ _ fun m => ?_
  rw [cV, ← cW, SigmaFrame.inf_σSup_eq]
  refine σSup_le _ _ fun n => ?_
  exact (inf_le_inf (mV (le_max_left m n)) (mW (le_max_right m n))).trans
    (le_σSup (fun n => V n ⊓ W n) (max m n))

theorem null_iff_rel (fit : IsFitted X) (ex : Exhausted μ) {u : X} :
    μ u = 0 ↔ (randomPart μ).rel ⊥ u := by
  constructor
  · rintro h _ ⟨V, fin, rfl⟩
    have := restrict_isFiniteValuation μ V fin
    refine (ran_rel_iff (μ.restrict V) fit _ _).mpr ?_
    have z : μ.restrict V u = 0 := le_zero_iff.mp ((μ.mono inf_le_right).trans h.le)
    rw [bot_inf_eq, SigmaValuation.map_bot, z]
    exact ⟨rfl, rfl⟩
  · intro h
    exact (ex.eq_iSup fun _ fin => measure_inf_eq_of_rel fit h fin).symm.trans μ.map_bot

theorem isFull_iff_null (fit : IsFitted X) (ex : Exhausted μ) {W : X} :
    IsFull μ W ↔ μ.outerSub (closedSub W) = 0 :=
  (isFull_iff_locallyNull fit).trans ex.locallyNull_iff

/-- The random part of a sum is the join of the random parts. -/
theorem randomPart_sum (fit : IsFitted X) (ex : Exhausted μ) (ey : Exhausted ν) :
    randomPart (sumLaw μ ν) = randomPart μ ⊔ randomPart ν := by
  refine (isFitted_eq_iff fit _ _).mpr fun U => ?_
  rw [sup_le_iff, randomPart_le_openSub _ fit, randomPart_le_openSub _ fit,
    randomPart_le_openSub _ fit, isFull_iff_null fit (Exhausted.sum ex ey), isFull_iff_null fit ex,
    isFull_iff_null fit ey, outerSub_sumLaw, add_eq_zero]

theorem restrict_outerSub_le (V : X) (Z : SigmaSublocale X) :
    (μ.restrict V).outerSub Z ≤ μ.outerSub Z :=
  _root_.le_iInf₂ fun _ le => (outerSub_le_of_le _ le).trans (μ.mono inf_le_right)

/-- If one random part lies in another and is null for the other valuation, the
first valuation is zero. -/
theorem eq_zero_of_le_of_null (fit : IsFitted X) (ex : Exhausted μ) (ey : Exhausted ν)
    (le : randomPart μ ≤ randomPart ν) (null : ν.outerSub (randomPart μ) = 0) : μ ⊤ = 0 := by
  have local_null (V : X) (fμ : μ V ≠ ⊤) (fν : ν V ≠ ⊤) : μ V = 0 := by
    have := restrict_isFiniteValuation μ V fμ
    have := restrict_isFiniteValuation ν V fν
    have sub : ran (μ.restrict V) ≤ ran (ν.restrict V) := by
      refine (ran_le_iff_full _ fit _).mpr fun U hU => ?_
      change ν (V ⊓ U) = ν (V ⊓ ⊤) at hU
      change μ (V ⊓ U) = μ (V ⊓ ⊤)
      rw [inf_top_eq] at hU ⊢
      have rel : (randomPart ν).rel V (V ⊓ U) := by
        rintro _ ⟨W, fW, rfl⟩
        have := restrict_isFiniteValuation ν W fW
        have key : ν (W ⊓ V) = ν (W ⊓ (V ⊓ U)) := by
          have m := ν.modular (V ⊓ U) (W ⊓ V)
          have t : ν (V ⊓ U ⊔ W ⊓ V) = ν V :=
            le_antisymm (ν.mono (sup_le inf_le_left inf_le_right))
              (hU.ge.trans (ν.mono le_sup_left))
          have b : V ⊓ U ⊓ (W ⊓ V) = W ⊓ (V ⊓ U) :=
            le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
              (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans inf_le_left)))
          rw [t, b, hU] at m
          exact (ENNReal.add_right_inj fν).mp m
        refine (ran_rel_iff (ν.restrict W) fit _ _).mpr ?_
        rw [← inf_assoc, inf_idem]
        exact ⟨key, rfl⟩
      have k := measure_inf_eq_of_rel fit (le _ _ rel) fμ
      rw [← inf_assoc, inf_idem] at k
      exact k.symm
    have z := (ran_le_iff_null _ fit _).mp sub (randomPart μ)
      (le_zero_iff.mp ((restrict_outerSub_le V _).trans null.le))
    have big : ran (μ.restrict V) ≤ randomPart μ :=
      SigmaSublocale.le_sSup ⟨V, fμ, rfl⟩
    have k := (outerSub_mono (μ.restrict V) big).trans z.le
    rw [ran_measure _ fit] at k
    change μ (V ⊓ ⊤) ≤ 0 at k
    rwa [inf_top_eq, le_zero_iff] at k
  obtain ⟨V, -, fin, cover⟩ := Exhausted.sum ex ey
  rw [← cover]
  exact null_σSup _ fun n => local_null _ (ENNReal.add_ne_top.mp (fin n)).1
    (ENNReal.add_ne_top.mp (fin n)).2

section Pair
variable (fit : IsFitted X) (ex : Exhausted μ) (ey : Exhausted ν) (act : IsActing a)
  (rμ : Stable a (randomPart μ)) (rν : Stable a (randomPart ν))
  (lμ : Exits μ a) (lν : Exits ν a)

include fit ex act lμ in
theorem exits_law {Z : SigmaSublocale X} (st : Stable a Z) :
    μ.outerSub Z = 0 ∨ randomPart μ ≤ Z := by
  have k := (exits_iff fit act).mp lμ Z st
  rwa [ex.locallyNull_iff] at k

include fit ex ey act rμ rν lμ lν in
/-- Two such valuations have the same random part or are mutually singular. -/
theorem randomPart_null_of_ne (ne : randomPart μ ≠ randomPart ν) :
    μ.outerSub (randomPart ν) = 0 := by
  rcases exits_law fit ex act lμ rν with h | le
  · exact h
  rcases exits_law fit ey act lν rμ with h | ge
  · exact le_zero_iff.mp ((outerSub_le_top μ _).trans
      (eq_zero_of_le_of_null fit ex ey le h).le)
  · exact (ne (le_antisymm le ge)).elim

include fit ex ey rμ rν in
theorem sum_stable : Stable a (randomPart (sumLaw μ ν)) := fun i => by
  rw [randomPart_sum fit ex ey, pullback_sup]
  exact sup_le_sup (rμ i) (rν i)

/-- The faithful law of the pair. -/
abbrev pairLaw : SigmaValuation (RandomSpace (sumLaw μ ν)) :=
  randomLaw fit (Exhausted.sum ex ey)

/-- The maps on the space of the pair. -/
abbrev pairMaps (i : ι) : RandomSpace (sumLaw μ ν) →σ RandomSpace (sumLaw μ ν) :=
  randomMaps (sum_stable fit ex ey rμ rν) i

/-- The part of the pair that comes from a sublocale of `X`. -/
abbrev inPair (μ ν : SigmaValuation X) (Z : SigmaSublocale X) :
    SigmaSublocale (RandomSpace (sumLaw μ ν)) :=
  pullback (SigmaSublocale.Quotient.mkHom (randomPart (sumLaw μ ν))) Z

theorem inPair_comap (Z : SigmaSublocale (RandomSpace (sumLaw μ ν))) :
    inPair μ ν (comap _ Z) = Z :=
  (comapOrderIso _).injective (Subtype.ext
    ((comap_pullback _ _).trans (inf_eq_left.mpr (comap_le _ _))))

/-- The outer measure of a region of the pair is the sum of the two outer measures. -/
theorem pair_mass (Z : SigmaSublocale (RandomSpace (sumLaw μ ν))) :
    (pairLaw fit ex ey).outerSub Z =
      μ.outerSub (comap _ Z) + ν.outerSub (comap _ Z) := by
  rw [← outerSub_sumLaw]
  apply le_antisymm
  · exact _root_.le_iInf₂ fun u le =>
      outerSub_le_of_le (pairLaw fit ex ey) ((comap_le_open _ _ _).mp le)
  · refine _root_.le_iInf₂ fun U le => ?_
    induction U using SigmaSublocale.Quotient.inductionOn
    exact outerSub_le_of_le (sumLaw μ ν) ((comap_le_open _ _ _).mpr le)

theorem pair_comap_stable {Z : SigmaSublocale (RandomSpace (sumLaw μ ν))}
    (st : Stable (pairMaps fit ex ey rμ rν) Z) : Stable a (comap _ Z) := fun i => by
  refine (gc_directImage_pullback (SigmaSublocale.Quotient.mkHom _) _ _).mpr ((st i).trans_eq ?_)
  conv_lhs => rw [← inPair_comap Z]
  rw [inPair, ← pullback_comp, ← pullback_comp]
  rfl

theorem inPair_stable {Z : SigmaSublocale X} (st : Stable a Z) :
    Stable (pairMaps fit ex ey rμ rν) (inPair μ ν Z) := fun i => by
  refine (pullback_mono _ (st i)).trans_eq ?_
  rw [inPair, ← pullback_comp, ← pullback_comp]
  rfl

include fit ex ey in
/-- The two random parts cover the pair. -/
theorem pair_cover : inPair μ ν (randomPart μ) ⊔ inPair μ ν (randomPart ν) = ⊤ := by
  rw [← pullback_sup, ← randomPart_sum fit ex ey]
  exact top_unique ((gc_directImage_pullback _ _ _).mp fun _ _ h =>
    SigmaSublocale.Quotient.mk_eq_mk.mpr h)

include act lμ lν in
/-- **Stable regions of the pair** are null, everything, or contain one of the two
random parts. In the last case they are null for the other valuation. -/
theorem pair_cases {Z : SigmaSublocale (RandomSpace (sumLaw μ ν))}
    (st : Stable (pairMaps fit ex ey rμ rν) Z) :
    (pairLaw fit ex ey).outerSub Z = 0 ∨
    (inPair μ ν (randomPart μ) ≤ Z ∧ ν.outerSub (comap _ Z) = 0) ∨
    (inPair μ ν (randomPart ν) ≤ Z ∧ μ.outerSub (comap _ Z) = 0) ∨ Z = ⊤ := by
  have sC := pair_comap_stable fit ex ey rμ rν st
  have eZ := inPair_comap Z
  rcases exits_law fit ex act lμ sC with a | a <;> rcases exits_law fit ey act lν sC with b | b
  · exact Or.inl (by rw [pair_mass, a, b, add_zero])
  · exact Or.inr (Or.inr (Or.inl ⟨(pullback_mono _ b).trans_eq eZ, a⟩))
  · exact Or.inr (Or.inl ⟨(pullback_mono _ a).trans_eq eZ, b⟩)
  · refine Or.inr (Or.inr (Or.inr (top_unique ?_)))
    rw [← pair_cover fit ex ey]
    exact sup_le ((pullback_mono _ a).trans_eq eZ) ((pullback_mono _ b).trans_eq eZ)

include act lμ lν in
/-- **The pair is minimal** when the two valuations have the same null opens. -/
theorem pair_dense [Countable ι] (same : ∀ u, μ u = 0 ↔ ν u = 0)
    {Z : SigmaSublocale (RandomSpace (sumLaw μ ν))}
    (st : Stable (pairMaps fit ex ey rμ rν) Z) (ne : Z ≠ ⊥) : IsDense Z := by
  have act' := randomMaps_acting (sum_stable fit ex ey rμ rν) act
  have fit' := Conditioning.fitted_quotient fit (randomPart (sumLaw μ ν))
  refine (covers_iff act').mp (fun W nW =>
    covers_of_trivial act' (fun W sW nW => ?_) nW) Z st ne
  have sC := pair_comap_stable fit ex ey rμ rν (stable_closedSub.mpr sW)
  induction W using SigmaSublocale.Quotient.inductionOn
  rename_i u
  have out (hμ : μ u = 0) (hν : ν u = 0) : False := nW <| Eq.symm <|
    SigmaSublocale.Quotient.mk_eq_mk.mpr ((null_iff_rel fit (Exhausted.sum ex ey)).mp
      ((congrArg₂ (· + ·) hμ hν).trans (add_zero _)))
  have miss : (comap (randomPart (sumLaw μ ν)) (closedSub
      (SigmaSublocale.Quotient.mk (randomPart (sumLaw μ ν)) u))).rel ⊥ u := by
    change SigmaSublocale.Quotient.mk (randomPart (sumLaw μ ν)) ⊥ ⊔ _ = _ ⊔ _
    rw [sup_idem]
    exact bot_sup_eq _
  rcases exits_law fit ex act lμ sC with a | a
  · rcases exits_law fit ey act lν sC with b | b
    · have full := (isFull_iff_null fit' (randomLaw_exhausted fit _)).mpr
        ((pair_mass fit ex ey (closedSub (SigmaSublocale.Quotient.mk _ u))).trans
          (by rw [a, b, add_zero]))
      have k := (randomPart_le_openSub _ fit').mpr full
      rw [randomLaw_faithful] at k
      exact ((le_open_iff_top_rel _ _).mp k).symm
    · have h := (null_iff_rel fit ey).mpr (b _ _ miss)
      exact (out ((same u).mpr h) h).elim
  · have h := (null_iff_rel fit ex).mpr (a _ _ miss)
    exact (out h ((same u).mp h)).elim

include fit ex ey act rμ lν in
/-- If the random parts meet, an open null for the first valuation is null for the
second. -/
theorem null_of_randomPart_meet [Countable ι] (meet : randomPart μ ⊓ randomPart ν ≠ ⊥) {u : X}
    (h : μ u = 0) : ν u = 0 := by
  obtain ⟨i₀, one⟩ := act.one
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨s, onto⟩ := exists_surjective_nat ι
  let W : X := σSup fun n => a (s n) u
  have below (i) : a i u ≤ W := by
    obtain ⟨n, rfl⟩ := onto i
    exact le_σSup (fun n => a (s n) u) n
  have nW : μ W = 0 := null_σSup _ fun n => by
    have k := pullback_of_rel (a (s n)) ((null_iff_rel fit ex).mp h)
    rw [SigmaFrameHom.map_bot] at k
    exact (null_iff_rel fit ex).mpr (rμ _ _ _ k)
  have sW : Stable a (closedSub W) := stable_closedSub.mpr fun i => by
    rw [SigmaFrameHom.map_σSup]
    refine σSup_le _ _ fun n => ?_
    obtain ⟨k, hk⟩ := act.comp i (s n)
    exact (hk u).ge.trans (below k)
  have miss : randomPart μ ≤ closedSub W := fun b c (r : b ⊔ W = c ⊔ W) => by
    have rel := (null_iff_rel fit ex).mp nW
    have key (d : X) : (randomPart μ).rel d (d ⊔ W) := by
      have k := (randomPart μ).sup_congr ((randomPart μ).refl d) rel
      rwa [sup_bot_eq] at k
    exact (randomPart μ).trans (key b) (r ▸ (randomPart μ).symm (key c))
  rcases exits_law fit ey act lν sW with n | le
  · refine (meet (bot_unique ?_)).elim
    have full := (randomPart_le_openSub ν fit).mpr ((isFull_iff_null fit ey).mpr n)
    exact (inf_le_inf miss full).trans ((inf_comm _ _).trans_le
      (openSub_inf_closedSub_eq_bot W).le)
  · have z : ν W = 0 := (null_iff_rel fit ey).mpr (le _ _ (by
      change ⊥ ⊔ W = W ⊔ W
      rw [bot_sup_eq, sup_idem]))
    exact le_zero_iff.mp ((ν.mono ((one u).ge.trans (below i₀))).trans z.le)

include fit ex ey act rμ rν lμ lν in
/-- With the same null opens, the two random parts overlap densely. -/
theorem pair_overlap_dense [Countable ι] (same : ∀ u, μ u = 0 ↔ ν u = 0) (pos : μ ⊤ ≠ 0) :
    IsDense (inPair μ ν (randomPart μ) ⊓ inPair μ ν (randomPart ν)) := by
  have key {κ : SigmaValuation X} (ek : Exhausted κ) (le : randomPart κ ≤ randomPart (sumLaw μ ν))
      (h : κ ⊤ ≠ 0) : inPair μ ν (randomPart κ) ≠ ⊥ := by
    intro e
    have c := comap_pullback (randomPart (sumLaw μ ν)) (randomPart κ)
    rw [inf_eq_left.mpr le] at c
    have b : randomPart κ = ⊥ := c.symm.trans ((comap_bot_iff _ _).mpr e)
    exact h ((null_iff_rel fit ek).mpr (by rw [b]; trivial))
  have sum := randomPart_sum fit ex ey
  have dμ := pair_dense fit ex ey act rμ rν lμ lν same
    (inPair_stable fit ex ey rμ rν rμ) (key ex (sum ▸ le_sup_left) pos)
  have dν := pair_dense fit ex ey act rμ rν lμ lν same
    (inPair_stable fit ex ey rμ rν rν) (key ey (sum ▸ le_sup_right) ((same ⊤).not.mp pos))
  exact IsDense.mono (le_inf (le_densestSub dμ) (le_densestSub dν)) densestSub_isDense

include fit ex ey act rμ rν lμ lν in
/-- **When two random parts meet**, for finite or infinite valuations. -/
theorem randomPart_inf_ne_bot_iff [Countable ι] (pos : μ ⊤ ≠ 0) :
    randomPart μ ⊓ randomPart ν ≠ ⊥ ↔ ∀ u, μ u = 0 ↔ ν u = 0 := by
  refine ⟨fun h _ => ⟨null_of_randomPart_meet fit ex ey act rμ lν h,
    null_of_randomPart_meet fit ey ex act rν lμ (by rwa [inf_comm])⟩, fun same e => ?_⟩
  have d := pair_overlap_dense fit ex ey act rμ rν lμ lν same pos
  rw [← (coframe_pullback _).map_inf, e, pullback_bot] at d
  have t := d.eq_bot (a := (⊤ : RandomSpace (sumLaw μ ν))) trivial
  have z := congrArg (pairLaw fit ex ey) t
  rw [SigmaValuation.map_bot] at z
  exact pos (add_eq_zero.mp (show μ ⊤ + ν ⊤ = 0 from z)).1

end Pair
end
end Random
