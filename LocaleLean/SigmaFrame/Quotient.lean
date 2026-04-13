/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale

/-!
# Quotient σ-frame by a σ-sublocale (σ-congruence)

Given a σ-sublocale `Y` of a σ-frame `α`, the quotient `α / Y` carries a natural
σ-frame structure, and the canonical map `mk : α → α / Y` is a σ-frame
homomorphism with the universal property: σ-frame homs `α →σ M` factoring
through `mk` correspond to σ-frame homs that are constant on `Y.rel`-classes.

This is standard universal algebra; the only essential use of `Classical.choice`
is to lift `ℕ → α / Y` to `ℕ → α` for the σSup definition.

## Main definitions

* `SigmaSublocale.Quotient Y` — the carrier type `Quotient Y.toSetoid`
* `SigmaSublocale.Quotient.mk : α → Y.Quotient` — quotient map
* `SigmaSublocale.Quotient.mkHom : α →σ Y.Quotient` — quotient map as a σ-frame hom
* `SigmaSublocale.Quotient.descend` — universal property: σ-frame homs out of `Y.Quotient`

## References

* Standard universal algebra (e.g., Picado-Pultr §III.5.1 for the frame analogue).
-/

universe u v

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- The quotient type `α / Y` for `Y : SigmaSublocale α`. -/
abbrev Quotient (Y : SigmaSublocale α) : Type u := _root_.Quotient Y.toSetoid

namespace Quotient

variable {Y : SigmaSublocale α}

/-- The quotient map `α → α / Y`. -/
def mk (Y : SigmaSublocale α) (a : α) : Y.Quotient := _root_.Quotient.mk Y.toSetoid a

theorem mk_eq_mk {a b : α} : mk Y a = mk Y b ↔ a ≡ b [σmod Y] := by
  constructor
  · exact _root_.Quotient.exact
  · exact fun h => _root_.Quotient.sound (s := Y.toSetoid) h

@[elab_as_elim]
protected theorem ind {motive : Y.Quotient → Prop} (h : ∀ a, motive (mk Y a)) :
    ∀ q, motive q := _root_.Quotient.ind h

protected theorem inductionOn {motive : Y.Quotient → Prop} (q : Y.Quotient)
    (h : ∀ a, motive (mk Y a)) : motive q := q.ind h

/-! ### Order, lattice, bounded order -/

/-- The order on the quotient: `[a] ≤ [b]` iff `a ⊓ b ≡ a [σmod Y]`. -/
instance : LE Y.Quotient where
  le := _root_.Quotient.lift₂ (fun a b => a ⊓ b ≡ a [σmod Y])
    (fun a b a' b' ha hb => by
      simp only [eq_iff_iff]
      have hab : a ⊓ b ≡ a' ⊓ b' [σmod Y] := Y.inf_congr ha hb
      constructor
      · intro h
        exact Y.trans (Y.symm hab) (Y.trans h ha)
      · intro h
        exact Y.trans hab (Y.trans h (Y.symm ha)))

theorem mk_le_mk {a b : α} : mk Y a ≤ mk Y b ↔ a ⊓ b ≡ a [σmod Y] := Iff.rfl

theorem mk_le_mk_of_le {a b : α} (h : a ≤ b) : mk Y a ≤ mk Y b :=
  mk_le_mk.mpr (by rw [inf_eq_left.mpr h]; exact Y.refl _)

instance : Top Y.Quotient := ⟨mk Y ⊤⟩
instance : Bot Y.Quotient := ⟨mk Y ⊥⟩

theorem mk_top : mk Y (⊤ : α) = ⊤ := rfl
theorem mk_bot : mk Y (⊥ : α) = ⊥ := rfl

instance : Min Y.Quotient where
  min := _root_.Quotient.lift₂ (fun a b => mk Y (a ⊓ b))
    (fun a b a' b' ha hb => _root_.Quotient.sound (Y.inf_congr ha hb))

instance : Max Y.Quotient where
  max := _root_.Quotient.lift₂ (fun a b => mk Y (a ⊔ b))
    (fun a b a' b' ha hb => _root_.Quotient.sound (Y.sup_congr ha hb))

theorem mk_inf (a b : α) : mk Y a ⊓ mk Y b = mk Y (a ⊓ b) := rfl
theorem mk_sup (a b : α) : mk Y a ⊔ mk Y b = mk Y (a ⊔ b) := rfl

instance : PartialOrder Y.Quotient where
  le_refl q := q.ind (fun a => mk_le_mk.mpr (by rw [inf_idem]; exact Y.refl _))
  le_trans q₁ q₂ q₃ := by
    refine q₁.ind (fun a => q₂.ind (fun b => q₃.ind (fun c h₁ h₂ => ?_)))
    rw [mk_le_mk] at h₁ h₂ ⊢
    -- h₁ : a ⊓ b ≡ a, h₂ : b ⊓ c ≡ b, want a ⊓ c ≡ a
    -- a ≡ a ⊓ b ≡ (a ⊓ b) ⊓ b (inf-idem on b? actually need different)
    -- Use: a ⊓ c ≡ (a ⊓ b) ⊓ c (by h₁ symm and inf_congr) = a ⊓ (b ⊓ c) ≡ a ⊓ b ≡ a
    have step1 : a ⊓ c ≡ (a ⊓ b) ⊓ c [σmod Y] :=
      Y.inf_congr (Y.symm h₁) (Y.refl c)
    have step2 : (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) := inf_assoc _ _ _
    have step3 : a ⊓ (b ⊓ c) ≡ a ⊓ b [σmod Y] := Y.inf_congr (Y.refl a) h₂
    exact Y.trans step1 (step2 ▸ Y.trans step3 h₁)
  le_antisymm q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b h₁ h₂ => ?_))
    rw [mk_le_mk] at h₁ h₂
    apply _root_.Quotient.sound
    -- h₁ : a ⊓ b ≡ a, h₂ : b ⊓ a ≡ b. So a ≡ a ⊓ b = b ⊓ a ≡ b.
    exact Y.trans (Y.symm h₁) (by rw [inf_comm]; exact h₂)

instance : Lattice Y.Quotient where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  inf_le_left q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b => ?_))
    rw [mk_inf, mk_le_mk, inf_right_comm, inf_idem]
    exact Y.refl _
  inf_le_right q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b => ?_))
    rw [mk_inf, mk_le_mk, inf_assoc, inf_idem]
    exact Y.refl _
  le_inf q₁ q₂ q₃ := by
    refine q₁.ind (fun a => q₂.ind (fun b => q₃.ind (fun c h₁ h₂ => ?_)))
    rw [mk_le_mk] at h₁ h₂
    rw [mk_inf, mk_le_mk, ← inf_assoc]
    -- a ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c. We have a ⊓ b ≡ a. So (a ⊓ b) ⊓ c ≡ a ⊓ c ≡ a.
    exact Y.trans (Y.inf_congr h₁ (Y.refl c)) h₂
  le_sup_left q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b => ?_))
    rw [mk_sup, mk_le_mk]
    -- a ⊓ (a ⊔ b) ≡ a (in α, equal to a)
    rw [inf_sup_self]; exact Y.refl _
  le_sup_right q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b => ?_))
    rw [mk_sup, mk_le_mk]
    rw [sup_comm, inf_sup_self]
    exact Y.refl _
  sup_le q₁ q₂ q₃ := by
    refine q₁.ind (fun a => q₂.ind (fun b => q₃.ind (fun c h₁ h₂ => ?_)))
    rw [mk_le_mk] at h₁ h₂
    rw [mk_sup, mk_le_mk, inf_sup_right]
    exact Y.sup_congr h₁ h₂

instance : BoundedOrder Y.Quotient where
  le_top q := by
    refine q.ind (fun a => ?_)
    change mk Y a ≤ mk Y ⊤
    rw [mk_le_mk, inf_top_eq]; exact Y.refl _
  bot_le q := by
    refine q.ind (fun a => ?_)
    change mk Y ⊥ ≤ mk Y a
    rw [mk_le_mk, bot_inf_eq]; exact Y.refl _

/-! ### Distributive lattice -/

instance : DistribLattice Y.Quotient where
  le_sup_inf q₁ q₂ q₃ := by
    refine q₁.ind (fun a => q₂.ind (fun b => q₃.ind (fun c => ?_)))
    -- (a ⊔ b) ⊓ (a ⊔ c) = a ⊔ b ⊓ c (in α via DistribLattice)
    change mk Y ((a ⊔ b) ⊓ (a ⊔ c)) ≤ mk Y (a ⊔ b ⊓ c)
    apply mk_le_mk_of_le
    exact le_sup_inf

/-! ### σ-complete lattice and σ-frame

`σSup` lifts via representatives chosen by `Quotient.out` (which uses
`Classical.choice`). Independence of choice follows from `σSup_congr`. -/

open SigmaCompleteLattice

/-- The σ-complete lattice σSup on the quotient. -/
noncomputable instance : SigmaCompleteLattice Y.Quotient where
  σSup f := mk Y (σSup (fun n => (f n).out))
  le_σSup f i := by
    conv_lhs => rw [← _root_.Quotient.out_eq (f i)]
    exact mk_le_mk_of_le (le_σSup (fun n => (f n).out) i)
  σSup_le f q h := by
    revert h
    refine q.ind (fun x => ?_)
    intro h
    rw [mk_le_mk, SigmaFrame.σSup_inf_eq]
    refine Y.σSup_congr (fun n => ?_)
    have hn := h n
    rw [show f n = mk Y (f n).out from (_root_.Quotient.out_eq _).symm, mk_le_mk] at hn
    exact hn

/-- The quotient map preserves σSup. -/
@[simp] theorem mk_σSup (f : ℕ → α) :
    mk Y (σSup f) = σSup (fun n => mk Y (f n)) := by
  -- σSup (mk ∘ f) = mk (σSup (fun n => (mk (f n)).out)) by definition of σSup on Quot
  -- Show mk (σSup f) = mk (σSup ((mk ∘ f).out)) via σSup_congr:
  -- f n ≡ (mk (f n)).out [Y] because mk (f n) = mk ((mk (f n)).out)
  change mk Y (σSup f) = mk Y (σSup (fun n => (mk Y (f n)).out))
  apply _root_.Quotient.sound (s := Y.toSetoid)
  refine Y.σSup_congr (fun n => ?_)
  -- Need: f n ≡ (mk Y (f n)).out [σmod Y]
  exact _root_.Quotient.exact ((_root_.Quotient.out_eq (mk Y (f n))).symm)

/-! ### σ-frame instance -/

noncomputable instance : SigmaFrame Y.Quotient where
  inf_σSup_le q f := by
    revert f
    refine q.ind (fun x f => ?_)
    apply le_of_eq
    -- LHS = RHS via:
    --   mk x ⊓ σSup f = mk x ⊓ mk (σSup f.out) = mk (x ⊓ σSup f.out)
    --                 = mk (σSup (x ⊓ f.out ·)) = σSup (mk (x ⊓ f.out ·))
    --                 = σSup (mk x ⊓ mk f.out ·) = σSup (mk x ⊓ f ·)
    have hRHS : σSup (fun n => mk Y x ⊓ f n) =
        mk Y (σSup (fun n => x ⊓ (f n).out)) := by
      rw [mk_σSup]
      congr 1; ext n
      conv_lhs => rw [show f n = mk Y (f n).out from (_root_.Quotient.out_eq _).symm]
      rw [mk_inf]
    have hLHS : (mk Y x ⊓ σSup f : Y.Quotient) =
        mk Y (σSup (fun n => x ⊓ (f n).out)) := by
      change mk Y x ⊓ mk Y (σSup (fun n => (f n).out)) = _
      rw [mk_inf, SigmaFrame.inf_σSup_eq]
    rw [hLHS, hRHS]

/-! ### Quotient map as a σ-frame homomorphism -/

/-- The quotient map `α →σ Y.Quotient`. -/
noncomputable def mkHom (Y : SigmaSublocale α) : α →σ Y.Quotient where
  toFun := mk Y
  map_inf' a b := (mk_inf a b).symm
  map_top' := mk_top
  map_bot' := mk_bot
  map_σSup' f := mk_σSup f

@[simp] theorem mkHom_apply (Y : SigmaSublocale α) (a : α) : mkHom Y a = mk Y a := rfl

@[simp] theorem mkHom_inf (Y : SigmaSublocale α) (a b : α) :
    mkHom Y (a ⊓ b) = mkHom Y a ⊓ mkHom Y b := (mk_inf a b).symm

@[simp] theorem mkHom_sup (Y : SigmaSublocale α) (a b : α) :
    mkHom Y (a ⊔ b) = mkHom Y a ⊔ mkHom Y b := (mk_sup a b).symm

/-! ### Universal property -/

variable {M : Type v} [SigmaFrame M]

/-- A σ-frame hom `φ : α →σ M` factors through `Y.Quotient` iff it respects `Y.rel`. -/
def descend (φ : α →σ M) (hφ : ∀ {a b}, a ≡ b [σmod Y] → φ a = φ b) :
    Y.Quotient →σ M where
  toFun := _root_.Quotient.lift (φ : α → M) (fun _ _ h => hφ h)
  map_inf' q₁ q₂ := by
    refine q₁.ind (fun a => q₂.ind (fun b => ?_))
    change φ (a ⊓ b) = φ a ⊓ φ b
    exact map_inf φ a b
  map_top' := show φ ⊤ = ⊤ from map_top φ
  map_bot' := show φ ⊥ = ⊥ from φ.map_bot'
  map_σSup' f := by
    change _root_.Quotient.lift (φ : α → M) _ (σSup f) =
        σSup (fun i => _root_.Quotient.lift (φ : α → M) _ (f i))
    -- σSup f on the quotient is mk Y (σSup f.out)
    change _root_.Quotient.lift (φ : α → M) _ (mk Y (σSup (fun n => (f n).out))) =
        σSup (fun i => _root_.Quotient.lift (φ : α → M) _ (f i))
    rw [show _root_.Quotient.lift (φ : α → M) (fun _ _ h => hφ h)
        (mk Y (σSup (fun n => (f n).out))) = (φ : α → M) (σSup (fun n => (f n).out)) from rfl]
    rw [SigmaFrameHomClass.map_σSup]
    congr 1; ext n
    conv_rhs => rw [← _root_.Quotient.out_eq (f n)]
    rfl

@[simp] theorem descend_mk (φ : α →σ M) (hφ : ∀ {a b}, a ≡ b [σmod Y] → φ a = φ b)
    (a : α) : descend φ hφ (mk Y a) = φ a := rfl

@[simp] theorem descend_comp_mkHom (φ : α →σ M)
    (hφ : ∀ {a b}, a ≡ b [σmod Y] → φ a = φ b) (a : α) :
    descend φ hφ (mkHom Y a) = φ a := rfl

/-- Uniqueness of the descended hom. -/
theorem descend_unique (φ : α →σ M) (hφ : ∀ {a b}, a ≡ b [σmod Y] → φ a = φ b)
    (g : Y.Quotient →σ M) (hg : ∀ a, g (mk Y a) = φ a) :
    g = descend φ hφ := by
  ext q
  refine q.ind (fun a => ?_)
  rw [hg, descend_mk]

end Quotient

end SigmaSublocale
