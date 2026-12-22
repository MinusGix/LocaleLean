/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ExitStrategy

/-! # The zero-one law for infinite measures, without choice

A valuation in the lower reals may be infinite. Suppose that the space is the union of an
increasing sequence of opens of bounded measure, an `Exhaustion`. Then the notions of the finite
theory are used on each of these parts:

* a sublocale is *locally null* if its part in each of them has arbitrarily small neighbourhoods;
* it is *locally deficient* if in one of them it misses a definite amount of measure;
* an open can be *left locally* if from each of them there is a strategy for leaving it.

A strategy that starts in an open `V` leaves `U` up to `W` exactly when the part of `V` that never
leaves `U` is inside `W` (`core_inf_le_openSub_iff`). So the zero-one law holds as before
(`Exhaustion.zero_one_iff`), and the random part exists (`Exhaustion.ran`).

For a bounded valuation these are the old notions (`Exhaustion.locallyNull_ofFinite`). What is new
is that maps can carry everything off to infinity. Such maps can be ergodic, but there may be an
open that they never leave. `LocaleLean.Constructive.Copies` has an example of each kind.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
variable {X ι : Type*} [SigmaFrame X] {a : ι → X →σ X} {U W V : X}

/-- **Strategies that start in `V`** are the neighbourhoods of the part of `V` that never leaves. -/
theorem core_inf_le_openSub_iff : core a U ⊓ openSub V ≤ openSub W ↔ Leaves a U W V := by
  constructor
  · intro h
    have le : leavesSub a U W ≤ core a U := by
      apply SigmaSublocale.le_sInf
      rintro _ ⟨i, rfl⟩
      rw [le_openSub_iff]
      intro z
      rw [top_inf_eq]
      exact ⟨fun l => l.down inf_le_right, fun l => .step i (l.down (by rw [inf_comm]))⟩
    have k := le_openSub_iff.mp ((inf_le_inf_right _ le).trans h)
    rw [openSub_inf_rel'] at k
    have k := k ⊤
    rw [top_inf_eq, inf_top_eq, inf_top_eq] at k
    exact k.mpr (.stop inf_le_left)
  · intro h
    have k := h.rel (Z := core a U) fun i =>
      le_openSub_iff.mp (SigmaSublocale.sInf_le ⟨i, rfl⟩)
    rw [le_openSub_iff, openSub_inf_rel', top_inf_eq, inf_comm]
    exact k

namespace LowerValuation

/-- An increasing sequence of opens of bounded measure that cover the space. -/
structure Exhaustion (μ : LowerValuation X) where
  /-- The parts. -/
  part : ℕ → X
  up (n : ℕ) : part n ≤ part (n + 1)
  cover : σSup part = ⊤
  bounded (n : ℕ) : (μ (part n)).Bounded

variable (μ : LowerValuation X)

/-- The part of the sublocale in `V` has arbitrarily small open neighbourhoods. -/
def NullOn (V : X) (Z : SigmaSublocale X) : Prop :=
  ∀ n, ∃ U, Z ⊓ openSub V ≤ openSub U ∧ Small μ n U

/-- Some fraction bounds the measure of the part of `U` in `V` and is below the measure of `V`. -/
def LessOn (V U : X) : Prop := ∃ n k, ¬ (μ (V ⊓ U)).lt n k ∧ (μ V).lt n k

/-- The restriction of a valuation to an open. -/
def restrict (V : X) : LowerValuation X where
  toFun U := μ (V ⊓ U)
  map_bot' := by rw [inf_bot_eq]; exact μ.map_bot'
  mono' h := μ.mono (inf_le_inf_left _ h)
  modular' U W := by rw [μ.modular, ← inf_sup_left, ← inf_inf_distrib_left]
  cont' f up n k h := by
    rw [SigmaFrame.inf_σSup_eq] at h
    exact μ.cont' (fun i => V ⊓ f i) (fun i => inf_le_inf_left _ (up i)) n k h

variable {μ}

theorem NullOn.mono {V V' : X} {Z : SigmaSublocale X} (h : NullOn μ V Z) (le : V' ≤ V) :
    NullOn μ V' Z :=
  fun n => (h n).imp fun _ k => ⟨(inf_le_inf_left _ (openSub_mono le)).trans k.1, k.2⟩

theorem nullOn_top {Z : SigmaSublocale X} : NullOn μ ⊤ Z ↔ Null μ Z := by
  unfold NullOn Null
  rw [openSub_top, inf_top_eq]

theorem lessOn_top {U : X} : LessOn μ ⊤ U ↔ LessThanFull μ U := by
  unfold LessOn LessThanFull
  rw [top_inf_eq]

namespace Exhaustion
variable (E : Exhaustion μ)

/-- A bounded valuation is exhausted by one step. -/
def ofFinite (fin : μ.Finite) : Exhaustion μ where
  part _ := ⊤
  up _ := le_rfl
  cover := σSup_const ⊤
  bounded _ := fin

/-- The sublocale is null on each part. -/
def LocallyNull (Z : SigmaSublocale X) : Prop := ∀ i, NullOn μ (E.part i) Z

/-- Some open neighbourhood misses a definite amount of measure on some part. -/
def LocallyDeficient (Z : SigmaSublocale X) : Prop :=
  ∃ U, Z ≤ openSub U ∧ ∃ i, LessOn μ (E.part i) U

/-- From each part there are strategies for leaving `U` that end in arbitrarily small opens. -/
def Exits (a : ι → X →σ X) (U : X) : Prop :=
  ∀ i n, ∃ W, Small μ n W ∧ Leaves a U W (E.part i)

variable {E}

theorem LocallyNull.mono {Y Z : SigmaSublocale X} (h : E.LocallyNull Z) (le : Y ≤ Z) :
    E.LocallyNull Y :=
  fun i n => (h i n).imp fun _ k => ⟨(inf_le_inf_right _ le).trans k.1, k.2⟩

/-- Being null on each part does not depend on the choice of the parts, as long as they are inside
each other. -/
theorem LocallyNull.change {F : Exhaustion μ} {Z : SigmaSublocale X} (h : E.LocallyNull Z)
    (le : ∀ i, ∃ j, F.part i ≤ E.part j) : F.LocallyNull Z :=
  fun i => (le i).elim fun j k => (h j).mono k

/-- For a bounded valuation nothing changes. -/
theorem locallyNull_ofFinite {fin : μ.Finite} {Z : SigmaSublocale X} :
    (ofFinite fin).LocallyNull Z ↔ Null μ Z :=
  ⟨fun h => nullOn_top.mp (h 0), fun h _ => nullOn_top.mpr h⟩

theorem locallyDeficient_ofFinite {fin : μ.Finite} {Z : SigmaSublocale X} :
    (ofFinite fin).LocallyDeficient Z ↔ Deficient μ Z :=
  exists_congr fun _ => and_congr_right' ⟨fun ⟨_, h⟩ => lessOn_top.mp h,
    fun h => ⟨0, lessOn_top.mpr h⟩⟩

theorem locallyNull_core_iff : E.LocallyNull (core a U) ↔ E.Exits a U := by
  refine forall_congr' fun i => forall_congr' fun n => exists_congr fun W => ?_
  rw [core_inf_le_openSub_iff, and_comm]

/-- The law for one open. -/
theorem exits_iff (act : IsActing a) :
    E.Exits a U ↔ ∀ Z, Stable a Z → Z ≤ openSub U → E.LocallyNull Z := by
  rw [← locallyNull_core_iff]
  refine ⟨fun h Z st le => h.mono ?_, fun h => h _ (core_stable act U) (core_le act U)⟩
  apply SigmaSublocale.le_sInf
  rintro _ ⟨i, rfl⟩
  exact st.le_openSub le i

/-- **The zero-one law for infinite measures, without choice.** Each open that misses measure
somewhere can be left from everywhere, exactly when each stable sublocale that misses measure
somewhere is null everywhere. -/
theorem zero_one_iff (act : IsActing a) :
    (∀ U, (∃ i, LessOn μ (E.part i) U) → E.Exits a U) ↔
      ∀ Z, Stable a Z → E.LocallyDeficient Z → E.LocallyNull Z :=
  ⟨fun h Z st ⟨U, le, less⟩ => (exits_iff act).mp (h U less) Z st le,
    fun h U less => (exits_iff act).mpr fun Z st le => h Z st ⟨U, le, less⟩⟩

/-! ### The random part -/

theorem restrict_finite (i : ℕ) : (μ.restrict (E.part i)).Finite :=
  (E.bounded i).mono (μ.mono inf_le_left)

variable (E) in
/-- The random part of an infinite valuation: the join of the random parts of its bounded parts. -/
def ran : SigmaSublocale X where
  rel U V := ∀ i, (LowerValuation.ran _ (E.restrict_finite i)).rel U V
  equiv := ⟨fun U _ => SigmaSublocale.refl _ U, fun h i => SigmaSublocale.symm _ (h i),
    fun h k i => SigmaSublocale.trans _ (h i) (k i)⟩
  inf_congr h k i := SigmaSublocale.inf_congr _ (h i) (k i)
  σSup_congr h i := SigmaSublocale.σSup_congr _ fun n => h n i

/-- The open neighbourhoods of the random part are the opens that have full measure on each
part. -/
theorem ran_le_openSub_iff : E.ran ≤ openSub U ↔ ∀ i, μ (E.part i) ≤ μ (E.part i ⊓ U) := by
  rw [le_openSub_iff]
  refine forall_congr' fun i => ?_
  rw [← le_openSub_iff, LowerValuation.ran_le_openSub_iff]
  change μ (E.part i ⊓ ⊤) ≤ _ ↔ _
  rw [inf_top_eq]
  exact Iff.rfl

theorem LocallyDeficient.not_ran_le {Z : SigmaSublocale X} (h : E.LocallyDeficient Z) :
    ¬ E.ran ≤ Z := by
  obtain ⟨U, hU, i, n, k, no, lt⟩ := h
  exact fun le => no (ran_le_openSub_iff.mp (le.trans hU) i _ _ lt)

end Exhaustion
end LowerValuation
end Constructive
