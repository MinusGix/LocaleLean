/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.LowerValuation

/-! # The zero-one law without choice

A family of maps acts on a space with a valuation. Classically, stable
sublocales obey a zero-one law exactly when each open of less than full measure
is *eventually left*: the part that stays inside it under some finite set of the
maps is as small as desired (`SigmaValuation.exits_iff`).

Without choice the right condition is that `U` can be left by a *strategy*. A
strategy is a well-founded plan. At each step it stops inside a small open, or
applies one more map, or splits the current open into countably many parts and
continues separately on each (`Leaves`). How long it runs may depend on what it
has seen so far. Strategies describe exactly the neighbourhoods of the part that
never leaves `U` (`core_le_openSub_iff`), and this gives the zero-one law
(`zero_one_iff`).

A finite set of maps that works everywhere is a special strategy
(`FiniteExits.exits`). The converse fails without further principles; see
`LocaleLean.Constructive.UniformExit`.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
variable {X ι : Type*} [SigmaFrame X]

/-- A plan for leaving `U` that ends inside `W`, for a start in the given open. -/
inductive Leaves (a : ι → X →σ X) (U W : X) : X → Prop
  | stop {x : X} : x ≤ W → Leaves a U W x
  | step (i : ι) {x : X} : Leaves a U W (x ⊓ a i U) → Leaves a U W x
  | split (s : ℕ → X) {x : X} : x ≤ σSup s → (∀ n, Leaves a U W (s n)) → Leaves a U W x

variable {a : ι → X →σ X} {U W : X}

theorem Leaves.down {x y : X} (h : Leaves a U W x) (le : y ≤ x) : Leaves a U W y := by
  induction h generalizing y with
  | stop hx => exact .stop (le.trans hx)
  | step i _ ih => exact .step i (ih (inf_le_inf_right _ le))
  | split s hx hs _ => exact .split s (le.trans hx) hs

/-- Inside a sublocale that stays in `U` forever, a strategy never gets
beyond `W`. -/
theorem Leaves.rel {Z : SigmaSublocale X} (stay : ∀ i, Z.rel ⊤ (a i U)) {x : X}
    (h : Leaves a U W x) : Z.rel x (x ⊓ W) := by
  induction h with
  | stop hx => rw [inf_eq_left.mpr hx]; exact Z.refl _
  | @step i x _ ih =>
    have k := Z.inf_congr (Z.refl x) (stay i)
    rw [inf_top_eq] at k
    exact Z.trans (Z.trans k ih) (Z.inf_congr (Z.symm k) (Z.refl W))
  | @split s x hx _ ih =>
    have k := Z.inf_congr (Z.refl x) (Z.σSup_congr ih)
    rw [← SigmaFrame.σSup_inf_eq, ← inf_assoc, inf_eq_left.mpr hx] at k
    exact k

/-- Two opens are identified when leaving `U` is equally possible from all
their parts. -/
def leavesSub (a : ι → X →σ X) (U W : X) : SigmaSublocale X where
  rel p q := ∀ z, Leaves a U W (p ⊓ z) ↔ Leaves a U W (q ⊓ z)
  equiv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h k z => (h z).trans (k z)⟩
  inf_congr {p p' q q'} hp hq z := by
    rw [inf_assoc, hp, inf_left_comm, hq, inf_left_comm, ← inf_assoc]
  σSup_congr {f g} h z := by
    have k (f g : ℕ → X) (h : ∀ i z, Leaves a U W (f i ⊓ z) ↔ Leaves a U W (g i ⊓ z))
        (l : Leaves a U W (σSup f ⊓ z)) : Leaves a U W (σSup g ⊓ z) :=
      .split (fun i => g i ⊓ z) (SigmaFrame.σSup_inf_eq g z).le fun i =>
        (h i z).mp (l.down (inf_le_inf_right z (le_σSup f i)))
    exact ⟨k f g h, k g f fun i z => (h i z).symm⟩

/-- **Strategies are the neighbourhoods of the part that never leaves.** -/
theorem core_le_openSub_iff : core a U ≤ openSub W ↔ Leaves a U W ⊤ := by
  constructor
  · intro h
    have le : leavesSub a U W ≤ core a U := by
      apply SigmaSublocale.le_sInf
      rintro _ ⟨i, rfl⟩
      rw [le_openSub_iff]
      intro z
      rw [top_inf_eq]
      exact ⟨fun l => l.down inf_le_right, fun l => .step i (l.down (by rw [inf_comm]))⟩
    have k := (le_openSub_iff.mp (le.trans h)) ⊤
    rw [top_inf_eq] at k
    exact k.mpr (.stop inf_le_left)
  · intro h
    have k := h.rel (Z := core a U) fun i =>
      le_openSub_iff.mp (SigmaSublocale.sInf_le ⟨i, rfl⟩)
    rw [top_inf_eq] at k
    exact le_openSub_iff.mpr k

namespace LowerValuation
variable {μ : LowerValuation X}

/-- The open can be left by strategies that end in arbitrarily small opens. -/
def Exits (μ : LowerValuation X) (a : ι → X →σ X) (U : X) : Prop :=
  ∀ n, ∃ W, Small μ n W ∧ Leaves a U W ⊤

theorem null_core_iff : Null μ (core a U) ↔ Exits μ a U := by
  refine forall_congr' fun n => exists_congr fun W => ?_
  rw [core_le_openSub_iff, and_comm]

/-- **The law for one open.** An open can be left exactly when every stable
sublocale inside it is null. -/
theorem exits_iff (act : IsActing a) :
    Exits μ a U ↔ ∀ Z, Stable a Z → Z ≤ openSub U → Null μ Z := by
  rw [← null_core_iff]
  refine ⟨fun h Z st le => h.mono ?_, fun h => h _ (core_stable act U) (core_le act U)⟩
  apply SigmaSublocale.le_sInf
  rintro _ ⟨i, rfl⟩
  exact st.le_openSub le i

/-- **The zero-one law without choice.** Each open of less than full measure can
be left exactly when each stable sublocale of less than full measure is null. -/
theorem zero_one_iff (act : IsActing a) :
    (∀ U, LessThanFull μ U → Exits μ a U) ↔ ∀ Z, Stable a Z → Deficient μ Z → Null μ Z :=
  ⟨fun h Z st ⟨U, le, less⟩ => (exits_iff act).mp (h U less) Z st le,
    fun h U less => (exits_iff act).mpr fun Z st le => h Z st ⟨U, le, less⟩⟩

variable (a) in
/-- The part of the space that is inside `U` under each of the listed maps. -/
def stays (U : X) : List ι → X
  | [] => ⊤
  | i :: l => a i U ⊓ stays U l

theorem leaves_stays (l : List ι) : ∀ x : X, x ⊓ stays a U l ≤ W → Leaves a U W x := by
  induction l with
  | nil => exact fun x h => .stop (by rwa [stays, inf_top_eq] at h)
  | cons i l ih => exact fun x h => .step i (ih _ (by rwa [inf_assoc]))

/-- One finite list of maps works for the whole space. -/
def FiniteExits (μ : LowerValuation X) (a : ι → X →σ X) (U : X) : Prop :=
  ∀ n, ∃ l : List ι, Small μ n (stays a U l)

theorem FiniteExits.exits (h : FiniteExits μ a U) : Exits μ a U := fun n => by
  obtain ⟨l, hl⟩ := h n
  exact ⟨_, hl, leaves_stays l ⊤ inf_le_right⟩

end LowerValuation
end Constructive
