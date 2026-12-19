/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.Tensor

/-! # Rectangle covers in the σ-frame tensor product

A relation closed downwards and under countable joins in each coordinate
respects all rectangle covers. To see this, interpret the tensor in the
σ-frame of such relations, ordered by inclusion.
-/

open SigmaCompleteLattice
namespace SigmaFrame.Tensor
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- A σ-ideal in each variable separately. -/
structure BiIdeal (D : X → Y → Prop) : Prop where
  down : ∀ {a b c d}, a ≤ c → b ≤ d → D c d → D a b
  bot_left : ∀ b, D ⊥ b
  bot_right : ∀ a, D a ⊥
  left : ∀ s b, (∀ i, D (s i) b) → D (σSup s) b
  right : ∀ a s, (∀ i, D a (s i)) → D a (σSup s)

namespace BiIdeal

private abbrev Rel (X Y : Type u) [SigmaFrame X] [SigmaFrame Y] :=
  {D : X → Y → Prop // BiIdeal D}

private def meet (P Q : Rel X Y) : Rel X Y :=
  ⟨fun a b => P.val a b ∧ Q.val a b, {
    down := fun h k t => ⟨P.property.down h k t.1, Q.property.down h k t.2⟩
    bot_left := fun b => ⟨P.property.bot_left b, Q.property.bot_left b⟩
    bot_right := fun a => ⟨P.property.bot_right a, Q.property.bot_right a⟩
    left := fun s b h =>
      ⟨P.property.left s b fun i => (h i).1, Q.property.left s b fun i => (h i).2⟩
    right := fun a s h =>
      ⟨P.property.right a s fun i => (h i).1, Q.property.right a s fun i => (h i).2⟩ }⟩

private def join {ι : Type} (f : ι → Rel X Y) : Rel X Y :=
  ⟨fun a b => ∀ P : Rel X Y, (∀ i, f i ≤ P) → P.val a b, {
    down := fun h k t P hp => P.property.down h k (t P hp)
    bot_left := fun b P _ => P.property.bot_left b
    bot_right := fun a P _ => P.property.bot_right a
    left := fun s b h P hp => P.property.left s b fun i => h i P hp
    right := fun a s h P hp => P.property.right a s fun i => h i P hp }⟩

private theorem incl {ι : Type} (f : ι → Rel X Y) (i : ι) : f i ≤ join f :=
  fun a b h _ hp => hp i a b h

private def residual (P : Rel X Y) (x : X) (y : Y) : Rel X Y :=
  ⟨fun a b => P.val (x ⊓ a) (y ⊓ b), {
    down := fun h k => P.property.down (inf_le_inf_left _ h) (inf_le_inf_left _ k)
    bot_left := fun b => by rw [inf_bot_eq]; exact P.property.bot_left _
    bot_right := fun a => by rw [inf_bot_eq]; exact P.property.bot_right _
    left := fun s b h => by rw [inf_σSup_eq]; exact P.property.left _ _ h
    right := fun a s h => by rw [inf_σSup_eq]; exact P.property.right _ _ h }⟩

private def both (P Q : Rel X Y) : Bool → Rel X Y
  | true => P
  | false => Q

private instance : SigmaFrame (Rel X Y) where
  inf := meet
  inf_le_left := fun _ _ _ _ h => h.1
  inf_le_right := fun _ _ _ _ h => h.2
  le_inf := fun _ _ _ h k a b t => ⟨h a b t, k a b t⟩
  sup := fun P Q => join (both P Q)
  le_sup_left := fun P Q => incl (both P Q) true
  le_sup_right := fun P Q => incl (both P Q) false
  sup_le := fun _ _ P h k a b t => t P (by rintro (_|_) <;> assumption)
  top := ⟨fun _ _ => True, by constructor <;> intros <;> trivial⟩
  le_top := fun _ _ _ _ => trivial
  bot := join (fun i : Empty => nomatch i)
  bot_le := fun P a b h => h P fun i => nomatch i
  σSup := join
  le_σSup := incl
  σSup_le := fun _ P h a b t => t P h
  inf_σSup_le := by
    intro P f a b h
    let Q := join fun i => meet P (f i)
    have ht : (residual Q a b).val a b := h.2 (residual Q a b) fun i x y t =>
      incl (fun j => meet P (f j)) i _ _
        ⟨P.property.down inf_le_left inf_le_left h.1,
          (f i).property.down inf_le_right inf_le_right t⟩
    change Q.val (a ⊓ a) (b ⊓ b) at ht
    rw [inf_idem, inf_idem] at ht
    exact ht

private def gen (x : X) (y : Y) : Rel X Y :=
  ⟨fun a b => ∀ P : Rel X Y, P.val x y → P.val a b, {
    down := fun h k t P hp => P.property.down h k (t P hp)
    bot_left := fun b P _ => P.property.bot_left b
    bot_right := fun a P _ => P.property.bot_right a
    left := fun s b h P hp => P.property.left s b fun i => h i P hp
    right := fun a s h P hp => P.property.right a s fun i => h i P hp }⟩

private theorem self (a : X) (b : Y) : (gen a b).val a b := fun _ h => h

private theorem gen_le {a : X} {b : Y} {P : Rel X Y} : gen a b ≤ P ↔ P.val a b :=
  ⟨fun h => h _ _ (self a b), fun h _ _ t => t P h⟩

private theorem mono {a c : X} {b d : Y} (h : a ≤ c) (k : b ≤ d) : gen a b ≤ gen c d :=
  gen_le.mpr ((gen c d).property.down h k (self _ _))

private theorem gen_inf (a c : X) (b d : Y) :
    gen (a ⊓ c) (b ⊓ d) = gen a b ⊓ gen c d := by
  refine le_antisymm (le_inf (mono inf_le_left inf_le_left) (mono inf_le_right inf_le_right)) ?_
  intro x y h
  let P := gen (a ⊓ c) (b ⊓ d)
  have t : (residual P x y).val x y := h.2 (residual P x y)
    (by rw [show (residual P x y).val c d = P.val (x ⊓ c) (y ⊓ d) from rfl,
            inf_comm x, inf_comm y]
        exact h.1 (residual P c d) (by
          change P.val (c ⊓ a) (d ⊓ b)
          rw [inf_comm c, inf_comm d]
          exact self _ _))
  change P.val (x ⊓ x) (y ⊓ y) at t
  rwa [inf_idem, inf_idem] at t

private theorem gen_top : gen (⊤ : X) (⊤ : Y) = ⊤ :=
  top_unique fun _ _ _ => (gen _ _).property.down le_top le_top (self _ _)

private def fst : X →σ Rel X Y where
  toFun a := gen a ⊤
  map_bot' := bot_unique (gen_le.mpr ((⊥ : Rel X Y).property.bot_left _))
  map_top' := gen_top
  map_inf' a c := by rw [← gen_inf, inf_idem]
  map_σSup' s := le_antisymm
    (gen_le.mpr ((σSup fun i => gen (s i) (⊤ : Y)).property.left s ⊤ fun i =>
      gen_le.mp (le_σSup (fun j => gen (s j) (⊤ : Y)) i)))
    (σSup_le _ _ fun i => mono (le_σSup _ i) le_rfl)

private def snd : Y →σ Rel X Y where
  toFun b := gen ⊤ b
  map_bot' := bot_unique (gen_le.mpr ((⊥ : Rel X Y).property.bot_right _))
  map_top' := gen_top
  map_inf' b d := by rw [← gen_inf, inf_idem]
  map_σSup' s := le_antisymm
    (gen_le.mpr ((σSup fun i => gen (⊤ : X) (s i)).property.right ⊤ s fun i =>
      gen_le.mp (le_σSup (fun j => gen (⊤ : X) (s j)) i)))
    (σSup_le _ _ fun i => mono le_rfl (le_σSup _ i))

variable [DecidableEq X] [DecidableEq Y]

private theorem lift_gen (a : X) (b : Y) :
    lift fst snd (tmul a b) = gen a b := by
  rw [lift_tmul]
  change gen a (⊤ : Y) ⊓ gen (⊤ : X) b = gen a b
  rw [← gen_inf, inf_top_eq, top_inf_eq]

/-- Extension of a rectangle test to tensor opens. -/
def holds {D : X → Y → Prop} (h : BiIdeal D) (W : X ⊗σ Y) : Prop :=
  lift fst snd W ≤ (⟨D, h⟩ : Rel X Y)

variable {D : X → Y → Prop} (h : BiIdeal D)

theorem holds_tmul {a : X} {b : Y} : h.holds (tmul a b) ↔ D a b := by
  rw [holds, lift_gen, gen_le]

theorem holds_mono {U V : X ⊗σ Y} (e : U ≤ V) (hv : h.holds V) : h.holds U :=
  ((lift fst snd).monotone e).trans hv

theorem holds_sup {U V : X ⊗σ Y} (hu : h.holds U) (hv : h.holds V) : h.holds (U ⊔ V) := by
  rw [holds, SigmaFrameHom.map_sup]
  exact sup_le hu hv

theorem holds_σSup {f : ℕ → X ⊗σ Y} (hf : ∀ n, h.holds (f n)) : h.holds (σSup f) := by
  rw [holds, SigmaFrameHom.map_σSup]
  exact σSup_le _ _ hf

end BiIdeal

variable [DecidableEq X] [DecidableEq Y]

/-- The countable rectangle basis, including the empty open. -/
theorem exists_rectangles (W : X ⊗σ Y) :
    ∃ a : ℕ → X, ∃ b : ℕ → Y, W = σSup fun i => tmul (a i) (b i) := by
  let π : FreeσFrame (X ⊕ Y) →σ X ⊗σ Y := PresentedRel.quotHom
  have aux (s : Finset (X ⊕ Y)) : ∃ a b, π (FreeσFrame.ofFinset s) = tmul a b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, ⊤, by rw [FreeσFrame.ofFinset_empty, π.map_top, tmul_top]⟩
    | @insert g s _ ih =>
      obtain ⟨a, b, e⟩ := ih
      rw [← Finset.singleton_union, FreeσFrame.ofFinset_union, FreeσFrame.ofFinset_singleton,
        π.map_inf, e]
      cases g with
      | inl x =>
        refine ⟨x ⊓ a, b, ?_⟩
        change inl x ⊓ tmul a b = _
        rw [tmul_def, tmul_def, SigmaFrameHom.map_inf, inf_assoc]
      | inr y =>
        refine ⟨a, y ⊓ b, ?_⟩
        change inr y ⊓ tmul a b = _
        rw [tmul_def, tmul_def, SigmaFrameHom.map_inf, inf_left_comm]
  induction W using SigmaSublocale.Quotient.inductionOn
  rename_i U
  change ∃ a : ℕ → X, ∃ b : ℕ → Y, π U = σSup fun i => tmul (a i) (b i)
  obtain ⟨f, hf, he⟩ := DownSetSigma.exists_eq_σSup_principal_or_bot U
  have hr (i : ℕ) : ∃ a b, π (f i) = tmul a b := by
    rcases hf i with e | ⟨s, e⟩
    · exact ⟨⊥, ⊥, by rw [e, π.map_bot, tmul_bot_left]⟩
    · rw [e]
      exact aux (OrderDual.ofDual s)
  choose a b hab using hr
  exact ⟨a, b, by rw [he, π.map_σSup]; exact congrArg σSup (funext hab)⟩

end
end SigmaFrame.Tensor
