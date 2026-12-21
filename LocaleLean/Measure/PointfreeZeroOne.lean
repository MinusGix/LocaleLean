/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Random
import LocaleLean.PullbackSublocale
import LocaleLean.Congruence.Dense

/-! # The zero-one law without points

A family of σ-frame endomorphisms closed under composition acts on a
σ-frame of opens. The family may be of any size, and no invertibility
or preservation of the valuation is assumed.

`Exits μ a` says that an open which is not of full measure is eventually
left: the measure of the part that stays in it under finitely many of the
maps can be made as small as desired. On a fitted σ-frame this condition
on opens is equivalent to the zero-one law for all sublocales
(`exits_iff`, and `finite_exits_iff` for a finite valuation).

`covers_iff` is the topological counterpart. It needs no valuation and no
fittedness.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaSublocale

/-- A family of endomorphisms that contains the identity and is closed
under composition. -/
structure IsActing {X ι : Type*} [SigmaFrame X] (a : ι → X →σ X) : Prop where
  one : ∃ i, ∀ u, a i u = u
  comp : ∀ i j, ∃ k, ∀ u, a k u = a i (a j u)

namespace SigmaSublocale
variable {X ι : Type*} [SigmaFrame X] (a : ι → X →σ X)

/-- Every map of the family sends `Z` into itself. -/
def Stable (Z : SigmaSublocale X) : Prop := ∀ i, Z ≤ pullback (a i) Z

variable {a}

theorem Stable.le_openSub {Z : SigmaSublocale X} (h : Stable a Z) {U : X} (le : Z ≤ openSub U)
    (i : ι) : Z ≤ openSub (a i U) :=
  (h i).trans ((pullback_mono _ le).trans_eq (pullback_openSub _ _))

/-- Finitely many steps inside an open neighbourhood. -/
theorem Stable.le_finset_inf {Z : SigmaSublocale X} (h : Stable a Z) {U : X}
    (le : Z ≤ openSub U) (s : Finset ι) : Z ≤ openSub (s.inf fun i => a i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, openSub_top]; exact le_top
  | insert i s _ ih => rw [Finset.inf_insert, openSub_inf]; exact le_inf (h.le_openSub le i) ih

/-- The part that stays in `U` under every map of the family. -/
def core (a : ι → X →σ X) (U : X) : SigmaSublocale X :=
  InfSet.sInf (Set.range fun i => openSub (a i U))

theorem core_stable (act : IsActing a) (U : X) : Stable a (core a U) := by
  intro i
  rw [core, pullback_sInf]
  apply SigmaSublocale.le_sInf
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := act.comp i j
  rw [pullback_openSub, ← hk]
  exact SigmaSublocale.sInf_le ⟨k, rfl⟩

theorem core_le (act : IsActing a) (U : X) : core a U ≤ openSub U := by
  obtain ⟨i, hi⟩ := act.one
  exact SigmaSublocale.sInf_le ⟨i, congrArg openSub (hi U)⟩

theorem stable_closedSub {W : X} : Stable a (closedSub W) ↔ ∀ i, a i W ≤ W := by
  refine forall_congr' fun i => ?_
  rw [pullback_closedSub]
  refine ⟨fun h => ?_, closedSub_anti⟩
  have k : (closedSub (a i W)).rel ⊥ (a i W) := by
    change ⊥ ⊔ _ = _ ⊔ _
    rw [bot_sup_eq, sup_idem]
  have l : ⊥ ⊔ W = a i W ⊔ W := h _ _ k
  rw [bot_sup_eq] at l
  exact le_sup_left.trans l.ge

/-- If the only opens that the family sends into themselves are the two trivial
ones, then countably many images of each nonempty open cover the whole. -/
theorem covers_of_trivial [Countable ι] (act : IsActing a)
    (triv : ∀ W, (∀ i, a i W ≤ W) → W ≠ ⊥ → W = ⊤) {U : X} (hU : U ≠ ⊥) :
    ∃ s : ℕ → ι, σSup (fun n => a (s n) U) = ⊤ := by
  obtain ⟨i, hi⟩ := act.one
  have : Nonempty ι := ⟨i⟩
  obtain ⟨s, onto⟩ := exists_surjective_nat ι
  have le (j) : a j U ≤ σSup fun n => a (s n) U := by
    obtain ⟨n, rfl⟩ := onto j
    exact le_σSup (fun n => a (s n) U) n
  refine ⟨s, triv _ (fun j => ?_) fun e => hU (bot_unique ?_)⟩
  · rw [SigmaFrameHom.map_σSup]
    refine σSup_le _ _ fun n => ?_
    obtain ⟨k, hk⟩ := act.comp j (s n)
    exact (hk U).ge.trans (le k)
  · exact ((hi U).ge.trans (le i)).trans e.le

/-- **The topological law without points.** Countably many images of
each nonempty open cover the whole exactly when every nonempty stable
sublocale is dense. -/
theorem covers_iff [Countable ι] (act : IsActing a) :
    (∀ U, U ≠ ⊥ → ∃ s : ℕ → ι, σSup (fun n => a (s n) U) = ⊤) ↔
      ∀ Z, Stable a Z → Z ≠ ⊥ → IsDense Z := by
  constructor
  · intro cover Z st ne U h
    by_contra hU
    obtain ⟨s, hs⟩ := cover U hU
    have rel (i) : Z.rel ⊥ (a i U) := by
      have k := pullback_of_rel (a i) h
      rw [SigmaFrameHom.map_bot] at k
      exact st i _ _ k
    have all := Z.σSup_congr fun n => rel (s n)
    have bot : σSup (fun _ : ℕ => (⊥ : X)) = ⊥ :=
      le_antisymm (σSup_le _ _ fun _ => le_rfl) bot_le
    rw [hs, bot] at all
    have k (A : X) : Z.rel ⊥ A := by
      have l := Z.inf_congr all (Z.refl A)
      rwa [bot_inf_eq, top_inf_eq] at l
    exact ne (bot_unique fun A B _ => Z.trans (Z.symm (k A)) (k B))
  · intro dense U hU
    refine covers_of_trivial act (fun W st nW => ?_) hU
    by_contra ne
    refine nW (dense _ (stable_closedSub.mpr st) (fun e => ne ?_) W ?_)
    · have k : (closedSub W).rel ⊥ ⊤ := by rw [e]; trivial
      change ⊥ ⊔ W = ⊤ ⊔ W at k
      rwa [bot_sup_eq, top_sup_eq] at k
    · change ⊥ ⊔ W = W ⊔ W
      rw [bot_sup_eq, sup_idem]

/-- An invertible map carries dense sublocales to dense ones. -/
theorem IsDense.pullback_of_inverse {f g : X →σ X} (gf : ∀ u, g (f u) = u)
    (fg : ∀ u, f (g u) = u) {Z : SigmaSublocale X} (h : IsDense Z) :
    IsDense (pullback f Z) := by
  intro U r
  have k := pullback_of_rel g r
  have e : pullback g (pullback f Z) = Z := by
    rw [← pullback_comp, show g.comp f = SigmaFrameHom.id from DFunLike.ext _ _ gf, pullback_id]
  rw [e, SigmaFrameHom.map_bot] at k
  rw [← fg U, h _ k, SigmaFrameHom.map_bot]

end SigmaSublocale

namespace SigmaValuation
variable {X ι : Type*} [SigmaFrame X] (μ : SigmaValuation X) (a : ι → X →σ X)

/-- An open has full measure if it loses nothing inside opens of finite measure. -/
def IsFull (U : X) : Prop := ∀ V, μ V ≠ ⊤ → μ (V ⊓ U) = μ V

/-- A sublocale is locally null if it is null inside every open of finite measure. -/
def LocallyNull (Z : SigmaSublocale X) : Prop :=
  ∀ V, μ V ≠ ⊤ → μ.outerSub (Z ⊓ openSub V) = 0

/-- The random part of a valuation that need not be finite: the join of the
random parts of its finite restrictions. -/
noncomputable def randomPart : SigmaSublocale X :=
  SupSet.sSup {Y | ∃ V : X, μ V ≠ ⊤ ∧ Random.ran (μ.restrict V) = Y}

/-- Its open neighbourhoods are the opens of full measure. -/
theorem randomPart_le_openSub (fit : IsFitted X) {U : X} :
    randomPart μ ≤ openSub U ↔ IsFull μ U := by
  rw [randomPart, _root_.sSup_le_iff]
  constructor
  · intro h V fin
    have := restrict_isFiniteValuation μ V fin
    have k := (Random.ran_le_openSub_iff (μ.restrict V) fit U).mp (h _ ⟨V, fin, rfl⟩)
    rwa [restrict_apply, restrict_apply, inf_top_eq] at k
  · rintro h _ ⟨V, fin, rfl⟩
    have := restrict_isFiniteValuation μ V fin
    refine (Random.ran_le_openSub_iff (μ.restrict V) fit U).mpr ?_
    rw [restrict_apply, restrict_apply, inf_top_eq]
    exact h V fin

/-- Every open that is not of full measure is eventually left. -/
def Exits : Prop :=
  ∀ U, ¬ IsFull μ U → ∀ V, μ V ≠ ⊤ → ⨅ s : Finset ι, μ (V ⊓ s.inf fun i => a i U) = 0

variable {μ a}

/-- The measure of the part that never leaves `U` is the limit of the
measures of the parts that have not yet left. -/
theorem outerSub_core (fit : IsFitted X) (U : X) {V : X} (fin : μ V ≠ ⊤) :
    μ.outerSub (core a U ⊓ openSub V) = ⨅ s : Finset ι, μ (V ⊓ s.inf fun i => a i U) := by
  classical
  let D (s : Finset ι) : X := V ⊓ s.inf fun i => a i U
  have anti : Antitone D := fun s t h => inf_le_inf_left _ (Finset.inf_mono h)
  have e : core a U ⊓ openSub V = InfSet.sInf (Set.range fun s => openSub (D s)) := by
    apply le_antisymm
    · apply SigmaSublocale.le_sInf
      rintro _ ⟨s, rfl⟩
      change _ ≤ openSub (V ⊓ _)
      rw [openSub_inf]
      refine le_inf inf_le_right (inf_le_left.trans ?_)
      induction s using Finset.induction_on with
      | empty => rw [Finset.inf_empty, openSub_top]; exact le_top
      | insert i s _ ih =>
        rw [Finset.inf_insert, openSub_inf]
        exact le_inf (SigmaSublocale.sInf_le (Set.mem_range_self i)) ih
    · refine le_inf ?_ ((SigmaSublocale.sInf_le (Set.mem_range_self ∅)).trans
        (openSub_mono inf_le_left))
      apply SigmaSublocale.le_sInf
      rintro _ ⟨i, rfl⟩
      refine (SigmaSublocale.sInf_le (Set.mem_range_self {i})).trans (openSub_mono ?_)
      exact inf_le_right.trans_eq Finset.inf_singleton
  have k := outerSubValuation_isCocontinuousOnFinite μ fit (Set.range fun s => openSub (D s))
    (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨_, ⟨s ∪ t, rfl⟩, openSub_mono (anti Finset.subset_union_left),
        openSub_mono (anti Finset.subset_union_right)⟩)
    ⟨_, ⟨∅, rfl⟩⟩
    ⟨_, ⟨∅, rfl⟩, (outerSub_openSub μ _).trans_lt
      ((μ.mono inf_le_left).trans_lt (lt_top_iff_ne_top.mpr fin))⟩
  change μ.outerSub _ = ⨅ Y ∈ Set.range fun s => openSub (D s), μ.outerSub Y at k
  rw [e, k, iInf_range]
  simp only [outerSub_openSub, D]

/-- **The zero-one law without points.** Every open of less than full
measure is eventually left exactly when every stable sublocale is locally
null or contains the random part. -/
theorem exits_iff (fit : IsFitted X) (act : IsActing a) :
    Exits μ a ↔ ∀ Z, Stable a Z → LocallyNull μ Z ∨ randomPart μ ≤ Z := by
  constructor
  · intro ex Z st
    rw [or_iff_not_imp_right]
    intro out V fin
    have : ∃ U, Z ≤ openSub U ∧ ¬ IsFull μ U := by
      by_contra! all
      exact out (fit _ _ fun U hU => (randomPart_le_openSub μ fit).mpr (all U hU))
    obtain ⟨U, le, nf⟩ := this
    refine le_zero_iff.mp ((_root_.le_iInf fun s => ?_).trans (ex U nf V fin).le)
    refine outerSub_le_of_le _ ?_
    rw [openSub_inf]
    exact le_inf inf_le_right (inf_le_left.trans (st.le_finset_inf le s))
  · intro law U nf V fin
    rw [← outerSub_core fit U fin]
    refine (law _ (core_stable act U)).resolve_right (fun h => nf ?_) V fin
    exact (randomPart_le_openSub μ fit).mp (h.trans (core_le act U))

section Finite
variable [IsFiniteValuation μ]

theorem isFull_iff {U : X} : IsFull μ U ↔ μ U = μ ⊤ := by
  refine ⟨fun h => by simpa using h ⊤ (measure_ne_top μ _), fun h V _ => ?_⟩
  have m := μ.modular V U
  have t : μ (V ⊔ U) = μ U := le_antisymm ((μ.le_map_top _).trans h.ge) (μ.mono le_sup_right)
  rw [t, add_comm] at m
  exact ((ENNReal.add_right_inj (measure_ne_top μ _)).mp m).symm

theorem locallyNull_iff {Z : SigmaSublocale X} : LocallyNull μ Z ↔ μ.outerSub Z = 0 := by
  refine ⟨fun h => ?_, fun h V _ => le_zero_iff.mp ((outerSub_mono μ inf_le_left).trans h.le)⟩
  have k := h ⊤ (measure_ne_top μ _)
  rwa [openSub_top, inf_top_eq] at k

theorem randomPart_eq_ran (fit : IsFitted X) : randomPart μ = Random.ran μ := by
  apply le_antisymm <;> refine fit _ _ fun U hU => ?_
  · exact (randomPart_le_openSub μ fit).mpr
      (isFull_iff.mpr ((Random.ran_le_openSub_iff μ fit U).mp hU))
  · exact (Random.ran_le_openSub_iff μ fit U).mpr
      (isFull_iff.mp ((randomPart_le_openSub μ fit).mp hU))

theorem exits_iff_finite : Exits μ a ↔
    ∀ U, μ U ≠ μ ⊤ → ⨅ s : Finset ι, μ (s.inf fun i => a i U) = 0 := by
  refine ⟨fun h U nf => ?_, fun h U nf V _ => ?_⟩
  · simpa using h U (isFull_iff.not.mpr nf) ⊤ (measure_ne_top μ _)
  · exact le_zero_iff.mp ((iInf_mono fun s => μ.mono inf_le_right).trans
      (h U (isFull_iff.not.mp nf)).le)

/-- The zero-one law for a finite valuation. -/
theorem finite_exits_iff (fit : IsFitted X) (act : IsActing a) :
    (∀ U, μ U ≠ μ ⊤ → ⨅ s : Finset ι, μ (s.inf fun i => a i U) = 0) ↔
      ∀ Z, Stable a Z → μ.outerSub Z = 0 ∨ Random.ran μ ≤ Z := by
  rw [← exits_iff_finite, exits_iff fit act, randomPart_eq_ran fit]
  simp only [locallyNull_iff]

/-- **On a faithful space the zero-one law makes every nonempty stable
sublocale dense.** Points can prevent this: a fixed point is stable, and it
is seldom dense. -/
theorem isDense_of_zero_one [Countable ι] (fit : IsFitted X) (act : IsActing a)
    (faith : Random.IsFaithful μ)
    (law : ∀ Z, Stable a Z → μ.outerSub Z = 0 ∨ Random.ran μ ≤ Z)
    {Z : SigmaSublocale X} (st : Stable a Z) (ne : Z ≠ ⊥) : IsDense Z := by
  refine (covers_iff act).mp (fun U => covers_of_trivial act fun W sW nW => ?_) Z st ne
  rcases law _ (stable_closedSub.mpr sW) with h | h
  · refine faith _ _ le_top ?_
    have e := outerSub_modular μ fit (openSub W) (closedSub W)
    rw [openSub_sup_closedSub, openSub_inf_closedSub_eq_bot, h, outerSub_bot,
      outerSub_openSub, outerSub_top, add_zero, add_zero] at e
    exact e
  · rw [(Random.ran_eq_top_iff μ fit).mpr faith] at h
    refine (nW ?_).elim
    have k : (⊥ : X) = W := h _ _ (show (closedSub W).rel ⊥ W by
      change ⊥ ⊔ W = W ⊔ W
      rw [bot_sup_eq, sup_idem])
    exact k.symm

end Finite

/-! ### One map -/

/-- The iterates of one map. -/
def iterates (f : X →σ X) : ℕ → X →σ X
  | 0 => SigmaFrameHom.id
  | n + 1 => f.comp (iterates f n)

theorem iterates_add (f : X →σ X) (m n : ℕ) (u : X) :
    iterates f (m + n) u = iterates f m (iterates f n u) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg f ih

theorem iterates_acting (f : X →σ X) : IsActing (iterates f) :=
  ⟨⟨0, fun _ => rfl⟩, fun m n => ⟨m + n, iterates_add f m n⟩⟩

theorem stable_iterates {f : X →σ X} {Z : SigmaSublocale X} :
    Stable (iterates f) Z ↔ Z ≤ pullback f Z := by
  refine ⟨fun h => ?_, fun h n => ?_⟩
  · refine (h 1).trans_eq (congrArg (pullback · Z) (DFunLike.ext _ _ fun _ => rfl))
  · induction n with
    | zero => exact (pullback_id Z).ge
    | succ n ih =>
      refine h.trans ((pullback_mono f ih).trans_eq ?_)
      exact (pullback_comp f (iterates f n) Z).symm

/-- **One map.** The chance of staying `n` steps in an open of less than full
measure tends to zero, for every such open, exactly when each sublocale
that the map sends into itself is null or contains the random part. -/
theorem one_map_iff [IsFiniteValuation μ] (fit : IsFitted X) (f : X →σ X) :
    (∀ U, μ U ≠ μ ⊤ → ⨅ n, μ ((Finset.range n).inf fun k => iterates f k U) = 0) ↔
      ∀ Z, Z ≤ pullback f Z → μ.outerSub Z = 0 ∨ Random.ran μ ≤ Z := by
  have e (U : X) : ⨅ n, μ ((Finset.range n).inf fun k => iterates f k U) =
      ⨅ s : Finset ℕ, μ (s.inf fun k => iterates f k U) := by
    apply le_antisymm
    · refine _root_.le_iInf fun s => ?_
      obtain ⟨n, hn⟩ := s.exists_nat_subset_range
      exact (_root_.iInf_le _ n).trans (μ.mono (Finset.inf_mono hn))
    · exact _root_.le_iInf fun n => _root_.iInf_le _ (Finset.range n)
  simp only [e, finite_exits_iff fit (iterates_acting f), stable_iterates]

end SigmaValuation
