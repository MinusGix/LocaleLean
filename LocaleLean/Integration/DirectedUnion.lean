/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrameHom

/-! # Countably directed unions of σ-frames

Every element comes from a stage and any countable list of stages
has an upper bound. This suffices to glue functions followed by
any equations whose inputs are countable.
-/

open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]

/-- An increasing family of embedded σ-frames, with a specified union. -/
structure DirectedUnion {ι : Type*} [Preorder ι] (X : ι → Type*) [∀ i, SigmaFrame (X i)]
    (Y : Type*) [SigmaFrame Y] where
  inc : ∀ i, X i →σ Y
  inj : ∀ i, Function.Injective (inc i)
  step : ∀ {i j}, i ≤ j → X i →σ X j
  comm : ∀ {i j} (h : i ≤ j) (x : X i), inc j (step h x) = inc i x
  one : ∀ y : Y, ∃ i, ∃ x : X i, inc i x = y
  upper : ∀ a : ℕ → ι, ∃ j, ∀ n, a n ≤ j

namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

theorem order (i : ι) (x y : X i) : U.inc i x ≤ U.inc i y ↔ x ≤ y :=
  ⟨fun k => inf_eq_left.mp (U.inj _ (((U.inc _).map_inf _ _).trans (inf_eq_left.mpr k))),
    fun k => (U.inc i).monotone k⟩

@[simp] theorem step_refl (i : ι) : U.step (le_refl i) = SigmaFrameHom.id :=
  SigmaFrameHom.ext fun _ => U.inj i (U.comm _ _)

theorem step_comp (h : i ≤ j) (l : j ≤ k) :
    (U.step l).comp (U.step h) = U.step (h.trans l) := by
  apply SigmaFrameHom.ext
  intro x
  exact U.inj k (by rw [SigmaFrameHom.comp_apply,U.comm,U.comm,U.comm])

theorem inc_comp (h : i ≤ j) : (U.inc j).comp (U.step h) = U.inc i :=
  SigmaFrameHom.ext (U.comm h)

include U in
theorem common (i j : ι) : ∃ k, i ≤ k ∧ j ≤ k := by
  obtain ⟨k,h⟩ := U.upper fun n => if n = 0 then i else j
  exact ⟨k,h 0,h 1⟩

theorem pair (a b : Y) : ∃ i, ∃ x y : X i, U.inc i x = a ∧ U.inc i y = b := by
  obtain ⟨i,x,rfl⟩ := U.one a
  obtain ⟨j,y,rfl⟩ := U.one b
  obtain ⟨k,h,l⟩ := U.common i j
  exact ⟨k,_,_,U.comm h x,U.comm l y⟩

theorem sequence (f : ℕ → Y) :
    ∃ i, ∃ g : ℕ → X i, ∀ n, U.inc i (g n) = f n := by
  choose a x hx using fun n => U.one (f n)
  obtain ⟨j,h⟩ := U.upper a
  exact ⟨j,fun n => U.step (h n) (x n),fun n => (U.comm _ _).trans (hx n)⟩

variable {T : Type*}

/-- Agreement with every transition map. -/
def Compatible (f : ∀ i, X i → T) :=
  ∀ ⦃i j⦄ (h : i ≤ j) (x : X i), f j (U.step h x) = f i x

def glue (f : ∀ i, X i → T) (y : Y) : T :=
  f _ (U.one y).choose_spec.choose

theorem glue_apply {f : ∀ i, X i → T} (q : U.Compatible f) (i : ι) (x : X i) :
    U.glue f (U.inc i x) = f i x := by
  unfold glue
  generalize e : U.inc i x = y
  let j := (U.one y).choose
  let z := (U.one y).choose_spec.choose
  have p : U.inc j z = y := (U.one y).choose_spec.choose_spec
  obtain ⟨k,l,r⟩ := U.common i j
  have s : U.step r z = U.step l x := U.inj k (by rw [U.comm,U.comm,p,e])
  exact (q r z).symm.trans ((congrArg (f k) s).trans (q l x))

theorem ext {a b : Y → T} (q : ∀ i x, a (U.inc i x) = b (U.inc i x)) : a = b := by
  funext y
  obtain ⟨i,x,rfl⟩ := U.one y
  exact q i x

theorem colimit (f : ∀ i, X i →σ Z) (q : U.Compatible (fun i => f i)) :
    ∃! g : Y →σ Z, ∀ i, g.comp (U.inc i) = f i := by
  let a := U.glue (T := Z) (fun i => f i)
  have p (i) (x : X i) : a (U.inc i x) = f i x := U.glue_apply q i x
  obtain ⟨j,_⟩ := U.one ⊥
  have b : a ⊥ = ⊥ := by rw [← (U.inc j).map_bot,p,(f j).map_bot]
  have t : a ⊤ = ⊤ := by rw [← (U.inc j).map_top,p,(f j).map_top]
  have m (x y) : a (x ⊓ y) = a x ⊓ a y := by
    obtain ⟨i,u,v,rfl,rfl⟩ := U.pair x y
    rw [← (U.inc i).map_inf,p,p,p,(f i).map_inf]
  have s (g : ℕ → Y) : a (σSup g) = σSup (fun n => a (g n)) := by
    obtain ⟨i,w,r⟩ := U.sequence g
    rw [← funext r,← (U.inc i).map_σSup,p,(f i).map_σSup]
    exact congrArg σSup (funext fun n => (p i (w n)).symm)
  let c : Y →σ Z := { toFun := a, map_bot' := b, map_top' := t, map_inf' := m, map_σSup' := s }
  refine ⟨c,fun i => SigmaFrameHom.ext (p i),fun g h => SigmaFrameHom.ext ?_⟩
  intro y
  obtain ⟨i,x,rfl⟩ := U.one y
  exact (DFunLike.congr_fun (h i) x).trans (p i x).symm

end DirectedUnion
end SigmaFrame
end
