/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.PresentedRel

/-!
# σ-frame tensor products

For σ-frames `α` and `β`, the **tensor product** `α ⊗σ β` is the coproduct in
the category of σ-frames: the universal σ-frame with σ-frame homs
`inl : α →σ α ⊗σ β` and `inr : β →σ α ⊗σ β` such that any pair of σ-frame
homs `f : α →σ γ`, `g : β →σ γ` factors uniquely as `tensorLift f g`.

Classically for spatial σ-frames `Opens X ⊗σ Opens Y ≅ Opens (X × Y)` (up to
the σ-completion of the Cartesian product topology); this is the pointfree
presentation of the product-space construction.

## Construction

We present `α ⊗σ β` via `PresentedRel` on generators `α ⊕ β`. The relations
record that the functions `Sum.inl` and `Sum.inr` (post-composed with the
quotient map) are σ-frame homs: each preserves `⊥`, `⊤`, `⊓`, and `σSup`.
This encodes the coproduct presentation of frames (`L ⊕ M` in the frame
category).

## Bilinear "tensor" `a ⊗ b`

The "bilinear" generators `a ⊗ b` of the usual tensor presentation are derived
as `tmul a b := inl a ⊓ inr b`. All bilinearity laws follow from the σ-hom
properties of `inl`/`inr` and σ-frame distributivity.

## Main definitions

* `SigmaFrame.TensorRel α β` — the defining relations.
* `SigmaFrame.Tensor α β` (notation `α ⊗σ β`) — the tensor product σ-frame.
* `SigmaFrame.Tensor.inl` / `inr` — the canonical σ-frame homs.
* `SigmaFrame.Tensor.tmul a b := inl a ⊓ inr b` — the bilinear generator.
* `SigmaFrame.Tensor.lift f g` — the universal-property lift of a pair of
  σ-frame homs `f : α →σ γ`, `g : β →σ γ`.

## Main results

* `SigmaFrame.Tensor.hom_ext` — σ-frame homs out of `α ⊗σ β` are determined by
  their actions on `inl a` and `inr b`.
* `SigmaFrame.Tensor.tmul_inf_tmul` — `(a₁ ⊗ b₁) ⊓ (a₂ ⊗ b₂) = (a₁ ⊓ a₂) ⊗ (b₁ ⊓ b₂)`.
* `SigmaFrame.Tensor.tmul_bot_left` / `tmul_bot_right` — `⊥ ⊗ b = ⊥ = a ⊗ ⊥`.
* `SigmaFrame.Tensor.tmul_top` — `⊤ ⊗ ⊤ = ⊤`.
-/

universe u v

namespace SigmaFrame

section Defn

variable (α β : Type u) [DecidableEq α] [DecidableEq β] [SigmaFrame α] [SigmaFrame β]

/-- Bilinearity relations on the free σ-frame over `α ⊕ β`: each of `Sum.inl`
and `Sum.inr` post-composed with `PresentedRel.unit` must become a σ-frame hom
in the presented quotient. -/
inductive TensorRel : FreeσFrame (α ⊕ β) → FreeσFrame (α ⊕ β) → Prop
  | inl_bot : TensorRel (FreeσFrame.unit (Sum.inl (⊥ : α))) ⊥
  | inl_top : TensorRel (FreeσFrame.unit (Sum.inl (⊤ : α))) ⊤
  | inl_inf (a₁ a₂ : α) :
      TensorRel (FreeσFrame.unit (Sum.inl (a₁ ⊓ a₂)))
        (FreeσFrame.unit (Sum.inl a₁) ⊓ FreeσFrame.unit (Sum.inl a₂))
  | inl_σSup (s : ℕ → α) :
      TensorRel (FreeσFrame.unit (Sum.inl (SigmaCompleteLattice.σSup s)))
        (SigmaCompleteLattice.σSup (fun n => FreeσFrame.unit (Sum.inl (s n))))
  | inr_bot : TensorRel (FreeσFrame.unit (Sum.inr (⊥ : β))) ⊥
  | inr_top : TensorRel (FreeσFrame.unit (Sum.inr (⊤ : β))) ⊤
  | inr_inf (b₁ b₂ : β) :
      TensorRel (FreeσFrame.unit (Sum.inr (b₁ ⊓ b₂)))
        (FreeσFrame.unit (Sum.inr b₁) ⊓ FreeσFrame.unit (Sum.inr b₂))
  | inr_σSup (s : ℕ → β) :
      TensorRel (FreeσFrame.unit (Sum.inr (SigmaCompleteLattice.σSup s)))
        (SigmaCompleteLattice.σSup (fun n => FreeσFrame.unit (Sum.inr (s n))))

/-- The σ-frame tensor product of `α` and `β`: the universal σ-frame with
canonical σ-hom injections from each. -/
abbrev Tensor : Type u := PresentedRel (α ⊕ β) (TensorRel α β)

end Defn

@[inherit_doc]
scoped infixr:70 " ⊗σ " => SigmaFrame.Tensor

namespace Tensor

variable {α β : Type u} [DecidableEq α] [DecidableEq β] [SigmaFrame α] [SigmaFrame β]

noncomputable instance : SigmaFrame (α ⊗σ β) :=
  inferInstanceAs (SigmaFrame (PresentedRel (α ⊕ β) (TensorRel α β)))

/-! ### Left and right injections as σ-frame homs -/

/-- Left injection as a σ-frame hom `α →σ α ⊗σ β`. -/
noncomputable def inl : α →σ α ⊗σ β where
  toFun a := PresentedRel.unit (R := TensorRel α β) (Sum.inl a)
  map_bot' := by
    change (PresentedRel.quotHom (FreeσFrame.unit (Sum.inl (⊥ : α))) : α ⊗σ β) = ⊥
    rw [PresentedRel.quotHom_unit,
        show (PresentedRel.unit (R := TensorRel α β) (Sum.inl (⊥ : α)))
            = PresentedRel.quot (FreeσFrame.unit (Sum.inl (⊥ : α))) from rfl,
        PresentedRel.quot_eq_of_R TensorRel.inl_bot,
        show (PresentedRel.quot (⊥ : FreeσFrame (α ⊕ β)) : α ⊗σ β)
            = PresentedRel.quotHom ⊥ from rfl,
        SigmaFrameHom.map_bot]
  map_top' := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inl (⊤ : α))) = ⊤
    rw [show (PresentedRel.unit (R := TensorRel α β) (Sum.inl (⊤ : α)))
          = PresentedRel.quot (FreeσFrame.unit (Sum.inl (⊤ : α))) from rfl,
        PresentedRel.quot_eq_of_R TensorRel.inl_top,
        show (PresentedRel.quot (⊤ : FreeσFrame (α ⊕ β)) : α ⊗σ β)
            = PresentedRel.quotHom ⊤ from rfl,
        map_top]
  map_inf' a₁ a₂ := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inl (a₁ ⊓ a₂))) =
      PresentedRel.unit (Sum.inl a₁) ⊓ PresentedRel.unit (Sum.inl a₂)
    rw [show (PresentedRel.unit (R := TensorRel α β) (Sum.inl (a₁ ⊓ a₂)))
          = PresentedRel.quot (FreeσFrame.unit (Sum.inl (a₁ ⊓ a₂))) from rfl,
        PresentedRel.quot_eq_of_R (TensorRel.inl_inf a₁ a₂)]
    change PresentedRel.quotHom
        (FreeσFrame.unit (Sum.inl a₁) ⊓ FreeσFrame.unit (Sum.inl a₂)) = _
    rw [SigmaFrameHom.map_inf]
    rfl
  map_σSup' s := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inl (SigmaCompleteLattice.σSup s))) =
      SigmaCompleteLattice.σSup
        (fun n => PresentedRel.unit (R := TensorRel α β) (Sum.inl (s n)))
    rw [show (PresentedRel.unit (R := TensorRel α β)
                (Sum.inl (SigmaCompleteLattice.σSup s)))
          = PresentedRel.quot
              (FreeσFrame.unit (Sum.inl (SigmaCompleteLattice.σSup s))) from rfl,
        PresentedRel.quot_eq_of_R (TensorRel.inl_σSup s)]
    change PresentedRel.quotHom
        (SigmaCompleteLattice.σSup (fun n => FreeσFrame.unit (Sum.inl (s n)))) = _
    rw [SigmaFrameHom.map_σSup]
    rfl

/-- Right injection as a σ-frame hom `β →σ α ⊗σ β`. -/
noncomputable def inr : β →σ α ⊗σ β where
  toFun b := PresentedRel.unit (R := TensorRel α β) (Sum.inr b)
  map_bot' := by
    change (PresentedRel.quotHom (FreeσFrame.unit (Sum.inr (⊥ : β))) : α ⊗σ β) = ⊥
    rw [PresentedRel.quotHom_unit,
        show (PresentedRel.unit (R := TensorRel α β) (Sum.inr (⊥ : β)))
            = PresentedRel.quot (FreeσFrame.unit (Sum.inr (⊥ : β))) from rfl,
        PresentedRel.quot_eq_of_R TensorRel.inr_bot,
        show (PresentedRel.quot (⊥ : FreeσFrame (α ⊕ β)) : α ⊗σ β)
            = PresentedRel.quotHom ⊥ from rfl,
        SigmaFrameHom.map_bot]
  map_top' := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inr (⊤ : β))) = ⊤
    rw [show (PresentedRel.unit (R := TensorRel α β) (Sum.inr (⊤ : β)))
          = PresentedRel.quot (FreeσFrame.unit (Sum.inr (⊤ : β))) from rfl,
        PresentedRel.quot_eq_of_R TensorRel.inr_top,
        show (PresentedRel.quot (⊤ : FreeσFrame (α ⊕ β)) : α ⊗σ β)
            = PresentedRel.quotHom ⊤ from rfl,
        map_top]
  map_inf' b₁ b₂ := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inr (b₁ ⊓ b₂))) =
      PresentedRel.unit (Sum.inr b₁) ⊓ PresentedRel.unit (Sum.inr b₂)
    rw [show (PresentedRel.unit (R := TensorRel α β) (Sum.inr (b₁ ⊓ b₂)))
          = PresentedRel.quot (FreeσFrame.unit (Sum.inr (b₁ ⊓ b₂))) from rfl,
        PresentedRel.quot_eq_of_R (TensorRel.inr_inf b₁ b₂)]
    change PresentedRel.quotHom
        (FreeσFrame.unit (Sum.inr b₁) ⊓ FreeσFrame.unit (Sum.inr b₂)) = _
    rw [SigmaFrameHom.map_inf]
    rfl
  map_σSup' s := by
    change (PresentedRel.unit (R := TensorRel α β) (Sum.inr (SigmaCompleteLattice.σSup s))) =
      SigmaCompleteLattice.σSup
        (fun n => PresentedRel.unit (R := TensorRel α β) (Sum.inr (s n)))
    rw [show (PresentedRel.unit (R := TensorRel α β)
                (Sum.inr (SigmaCompleteLattice.σSup s)))
          = PresentedRel.quot
              (FreeσFrame.unit (Sum.inr (SigmaCompleteLattice.σSup s))) from rfl,
        PresentedRel.quot_eq_of_R (TensorRel.inr_σSup s)]
    change PresentedRel.quotHom
        (SigmaCompleteLattice.σSup (fun n => FreeσFrame.unit (Sum.inr (s n)))) = _
    rw [SigmaFrameHom.map_σSup]
    rfl

@[simp] theorem inl_apply (a : α) :
    (inl : α →σ α ⊗σ β) a = PresentedRel.unit (Sum.inl a) := rfl

@[simp] theorem inr_apply (b : β) :
    (inr : β →σ α ⊗σ β) b = PresentedRel.unit (Sum.inr b) := rfl

/-! ### Universal property -/

variable {γ : Type v} [SigmaFrame γ]

/-- Function on the generator type `α ⊕ β` given by a pair of σ-homs. -/
private noncomputable def liftFun (f : α →σ γ) (g : β →σ γ) : α ⊕ β → γ
  | Sum.inl a => f a
  | Sum.inr b => g b

private theorem lift_respects (f : α →σ γ) (g : β →σ γ)
    {x y : FreeσFrame (α ⊕ β)} (h : TensorRel α β x y) :
    FreeσFrame.lift (liftFun f g) x = FreeσFrame.lift (liftFun f g) y := by
  cases h with
  | inl_bot =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_bot]
    exact f.map_bot'
  | inl_top =>
    rw [FreeσFrame.lift_unit, map_top]
    exact map_top f
  | inl_inf a₁ a₂ =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_inf,
        FreeσFrame.lift_unit, FreeσFrame.lift_unit]
    exact SigmaFrameHom.map_inf f a₁ a₂
  | inl_σSup s =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_σSup]
    change f (SigmaCompleteLattice.σSup s) = _
    rw [SigmaFrameHom.map_σSup]
    congr 1; funext n; rw [FreeσFrame.lift_unit]; rfl
  | inr_bot =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_bot]
    exact g.map_bot'
  | inr_top =>
    rw [FreeσFrame.lift_unit, map_top]
    exact map_top g
  | inr_inf b₁ b₂ =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_inf,
        FreeσFrame.lift_unit, FreeσFrame.lift_unit]
    exact SigmaFrameHom.map_inf g b₁ b₂
  | inr_σSup s =>
    rw [FreeσFrame.lift_unit, SigmaFrameHom.map_σSup]
    change g (SigmaCompleteLattice.σSup s) = _
    rw [SigmaFrameHom.map_σSup]
    congr 1; funext n; rw [FreeσFrame.lift_unit]; rfl

/-- **Universal property**: given σ-homs `f : α →σ γ` and `g : β →σ γ`, there
is a unique σ-hom `lift f g : α ⊗σ β →σ γ` with
`(lift f g).comp inl = f` and `(lift f g).comp inr = g`. -/
noncomputable def lift (f : α →σ γ) (g : β →σ γ) : α ⊗σ β →σ γ :=
  PresentedRel.lift (liftFun f g) (lift_respects f g)

@[simp] theorem lift_inl (f : α →σ γ) (g : β →σ γ) (a : α) :
    lift f g ((inl : α →σ α ⊗σ β) a) = f a := by
  change PresentedRel.lift (liftFun f g) (lift_respects f g)
      (PresentedRel.unit (Sum.inl a)) = f a
  rw [PresentedRel.lift_unit]
  rfl

@[simp] theorem lift_inr (f : α →σ γ) (g : β →σ γ) (b : β) :
    lift f g ((inr : β →σ α ⊗σ β) b) = g b := by
  change PresentedRel.lift (liftFun f g) (lift_respects f g)
      (PresentedRel.unit (Sum.inr b)) = g b
  rw [PresentedRel.lift_unit]
  rfl

theorem lift_comp_inl (f : α →σ γ) (g : β →σ γ) :
    (lift f g).comp inl = f := by
  ext a
  exact lift_inl f g a

theorem lift_comp_inr (f : α →σ γ) (g : β →σ γ) :
    (lift f g).comp inr = g := by
  ext b
  exact lift_inr f g b

theorem lift_unique (f : α →σ γ) (g : β →σ γ) (ψ : α ⊗σ β →σ γ)
    (hl : ∀ a, ψ ((inl : α →σ α ⊗σ β) a) = f a)
    (hr : ∀ b, ψ ((inr : β →σ α ⊗σ β) b) = g b) :
    ψ = lift f g := by
  apply PresentedRel.lift_unique
  rintro (a | b)
  · exact hl a
  · exact hr b

/-! ### Extensionality -/

/-- **Extensionality**: two σ-frame homs out of the tensor product are equal iff
they agree on every `inl a` and `inr b`. -/
theorem hom_ext {ψ φ : α ⊗σ β →σ γ}
    (hl : ∀ a, ψ ((inl : α →σ α ⊗σ β) a) = φ ((inl : α →σ α ⊗σ β) a))
    (hr : ∀ b, ψ ((inr : β →σ α ⊗σ β) b) = φ ((inr : β →σ α ⊗σ β) b)) :
    ψ = φ := by
  have eq1 : ψ = lift (φ.comp inl) (φ.comp inr) := by
    apply lift_unique
    · intro a; rw [SigmaFrameHom.comp_apply]; exact hl a
    · intro b; rw [SigmaFrameHom.comp_apply]; exact hr b
  have eq2 : φ = lift (φ.comp inl) (φ.comp inr) := by
    apply lift_unique
    · intro a; rw [SigmaFrameHom.comp_apply]
    · intro b; rw [SigmaFrameHom.comp_apply]
  exact eq1.trans eq2.symm

/-! ### Bilinear tensor `a ⊗ b` -/

/-- The "bilinear" tensor generator: `a ⊗ b := inl a ⊓ inr b`. -/
noncomputable def tmul (a : α) (b : β) : α ⊗σ β :=
  (inl : α →σ α ⊗σ β) a ⊓ (inr : β →σ α ⊗σ β) b

@[inherit_doc]
scoped infixr:70 " ⊗' " => SigmaFrame.Tensor.tmul

@[simp] theorem tmul_def (a : α) (b : β) :
    tmul a b = (inl : α →σ α ⊗σ β) a ⊓ (inr : β →σ α ⊗σ β) b := rfl

/-- Bottom in the left argument: `⊥ ⊗ b = ⊥`. -/
@[simp] theorem tmul_bot_left (b : β) : tmul (⊥ : α) b = (⊥ : α ⊗σ β) := by
  rw [tmul_def]
  rw [SigmaFrameHom.map_bot, bot_inf_eq]

/-- Bottom in the right argument: `a ⊗ ⊥ = ⊥`. -/
@[simp] theorem tmul_bot_right (a : α) : tmul a (⊥ : β) = (⊥ : α ⊗σ β) := by
  rw [tmul_def]
  rw [SigmaFrameHom.map_bot, inf_bot_eq]

/-- Top: `⊤ ⊗ ⊤ = ⊤`. -/
@[simp] theorem tmul_top : tmul (⊤ : α) (⊤ : β) = (⊤ : α ⊗σ β) := by
  rw [tmul_def, map_top, map_top, inf_top_eq]

/-- Meet of tensors: `(a₁ ⊗ b₁) ⊓ (a₂ ⊗ b₂) = (a₁ ⊓ a₂) ⊗ (b₁ ⊓ b₂)`. -/
theorem tmul_inf_tmul (a₁ a₂ : α) (b₁ b₂ : β) :
    tmul a₁ b₁ ⊓ tmul a₂ b₂ = tmul (a₁ ⊓ a₂) (b₁ ⊓ b₂) := by
  rw [tmul_def, tmul_def, tmul_def, SigmaFrameHom.map_inf, SigmaFrameHom.map_inf]
  -- Goal: (inl a₁ ⊓ inr b₁) ⊓ (inl a₂ ⊓ inr b₂) = (inl a₁ ⊓ inl a₂) ⊓ (inr b₁ ⊓ inr b₂)
  grind

/-- Left join: `(a₁ ⊔ a₂) ⊗ b = (a₁ ⊗ b) ⊔ (a₂ ⊗ b)`. -/
theorem tmul_sup_left (a₁ a₂ : α) (b : β) :
    tmul (a₁ ⊔ a₂) b = tmul a₁ b ⊔ tmul a₂ b := by
  rw [tmul_def, tmul_def, tmul_def, SigmaFrameHom.map_sup, inf_sup_right]

/-- Right join: `a ⊗ (b₁ ⊔ b₂) = (a ⊗ b₁) ⊔ (a ⊗ b₂)`. -/
theorem tmul_sup_right (a : α) (b₁ b₂ : β) :
    tmul a (b₁ ⊔ b₂) = tmul a b₁ ⊔ tmul a b₂ := by
  rw [tmul_def, tmul_def, tmul_def, SigmaFrameHom.map_sup, inf_sup_left]

/-- Left σ-join: `(⋁σ aᵢ) ⊗ b = ⋁σ (aᵢ ⊗ b)`. -/
theorem tmul_σSup_left (s : ℕ → α) (b : β) :
    tmul (SigmaCompleteLattice.σSup s) b =
      SigmaCompleteLattice.σSup (fun n => tmul (s n) b) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σSup]
  exact SigmaFrame.σSup_inf_eq _ _

/-- Right σ-join: `a ⊗ (⋁σ bᵢ) = ⋁σ (a ⊗ bᵢ)`. -/
theorem tmul_σSup_right (a : α) (s : ℕ → β) :
    tmul a (SigmaCompleteLattice.σSup s) =
      SigmaCompleteLattice.σSup (fun n => tmul a (s n)) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σSup]
  exact SigmaFrame.inf_σSup_eq _ _

/-- `tmul` distributes over `σiSup` on the left (Encodable index). -/
theorem tmul_σiSup_left {ι : Type*} [Encodable ι] (s : ι → α) (b : β) :
    tmul (SigmaCompleteLattice.σiSup s) b =
      SigmaCompleteLattice.σiSup (fun i => tmul (s i) b) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σiSup]
  exact SigmaCompleteLattice.σiSup_inf_eq _ _

/-- `tmul` distributes over `σiSup` on the right (Encodable index). -/
theorem tmul_σiSup_right {ι : Type*} [Encodable ι] (a : α) (s : ι → β) :
    tmul a (SigmaCompleteLattice.σiSup s) =
      SigmaCompleteLattice.σiSup (fun i => tmul a (s i)) := by
  simp only [tmul_def]
  rw [SigmaFrameHom.map_σiSup]
  exact SigmaCompleteLattice.inf_σiSup_eq _ _

/-- `tmul` distributes over `Finset.sup` on the left. -/
theorem tmul_finset_sup_left {ι : Type*} (s : Finset ι) (f : ι → α) (b : β) :
    tmul (s.sup f) b = s.sup (fun i => tmul (f i) b) := by
  induction s using Finset.cons_induction with
  | empty => simp [tmul_def, SigmaFrameHom.map_bot]
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sup_cons, tmul_sup_left, ih]

/-- `tmul` distributes over `Finset.sup` on the right. -/
theorem tmul_finset_sup_right {ι : Type*} (a : α) (s : Finset ι) (f : ι → β) :
    tmul a (s.sup f) = s.sup (fun i => tmul a (f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tmul_def, SigmaFrameHom.map_bot]
  | cons b s hb ih =>
    rw [Finset.sup_cons, Finset.sup_cons, tmul_sup_right, ih]

/-! ### Universal property for bilinear generators -/

/-- Evaluation of `lift f g` on a bilinear tensor: `lift f g (a ⊗ b) = f a ⊓ g b`. -/
@[simp] theorem lift_tmul (f : α →σ γ) (g : β →σ γ) (a : α) (b : β) :
    lift f g (tmul a b) = f a ⊓ g b := by
  rw [tmul_def, SigmaFrameHom.map_inf, lift_inl, lift_inr]

/-! ### Swap: `α ⊗σ β ≅ β ⊗σ α`

The symmetry isomorphism of the tensor product. Defined as the lift of the
swapped injections `inr : α →σ β ⊗σ α` and `inl : β →σ β ⊗σ α`. -/

/-- Swap the two factors of a tensor product: `inl a ↦ inr a`, `inr b ↦ inl b`. -/
noncomputable def swap : α ⊗σ β →σ β ⊗σ α :=
  lift (inr : α →σ β ⊗σ α) (inl : β →σ β ⊗σ α)

@[simp] theorem swap_inl (a : α) :
    (swap : α ⊗σ β →σ β ⊗σ α) ((inl : α →σ α ⊗σ β) a) = inr a :=
  lift_inl _ _ a

@[simp] theorem swap_inr (b : β) :
    (swap : α ⊗σ β →σ β ⊗σ α) ((inr : β →σ α ⊗σ β) b) = inl b :=
  lift_inr _ _ b

@[simp] theorem swap_tmul (a : α) (b : β) :
    (swap : α ⊗σ β →σ β ⊗σ α) (tmul a b) = tmul b a := by
  rw [tmul_def, SigmaFrameHom.map_inf, swap_inl, swap_inr, tmul_def, inf_comm]

/-- Swap is an involution. -/
theorem swap_comp_swap :
    (swap : β ⊗σ α →σ α ⊗σ β).comp (swap : α ⊗σ β →σ β ⊗σ α) = SigmaFrameHom.id := by
  apply hom_ext
  · intro a
    rw [SigmaFrameHom.comp_apply, swap_inl, swap_inr, SigmaFrameHom.id_apply]
  · intro b
    rw [SigmaFrameHom.comp_apply, swap_inr, swap_inl, SigmaFrameHom.id_apply]

@[simp] theorem swap_swap (x : α ⊗σ β) :
    (swap : β ⊗σ α →σ α ⊗σ β) ((swap : α ⊗σ β →σ β ⊗σ α) x) = x := by
  have := swap_comp_swap (α := α) (β := β)
  exact congrArg (· x) this

/-- Lifting factors through `swap`: `lift f g = (lift g f).comp swap`. Useful
for reducing commutativity statements to an application of `swap`. -/
theorem lift_comp_swap (f : α →σ γ) (g : β →σ γ) :
    (lift g f : β ⊗σ α →σ γ).comp (swap : α ⊗σ β →σ β ⊗σ α) = lift f g := by
  apply hom_ext
  · intro a
    rw [SigmaFrameHom.comp_apply, swap_inl, lift_inr, lift_inl]
  · intro b
    rw [SigmaFrameHom.comp_apply, swap_inr, lift_inl, lift_inr]

/-- Naturality of `lift` in the target: post-composing with a σ-frame hom
pushes through into each component.  `h.comp (lift f g) = lift (h.comp f) (h.comp g)`. -/
theorem comp_lift {δ : Type*} [SigmaFrame δ]
    (h : γ →σ δ) (f : α →σ γ) (g : β →σ γ) :
    h.comp (lift f g) = lift (h.comp f) (h.comp g) := by
  apply hom_ext
  · intro a
    rw [SigmaFrameHom.comp_apply, lift_inl, lift_inl, SigmaFrameHom.comp_apply]
  · intro b
    rw [SigmaFrameHom.comp_apply, lift_inr, lift_inr, SigmaFrameHom.comp_apply]

end Tensor

end SigmaFrame
