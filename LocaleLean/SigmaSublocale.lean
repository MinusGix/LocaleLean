/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import LocaleLean.SigmaFrameHom

/-!
# Sigma-sublocales

A *σ-sublocale* `Y` of a σ-locale `X` is presented as a congruence relation `=_Y` on
the σ-frame `O(X)`, compatible with finite meets (`⊓`) and countable joins (`σSup`).

Since `σSup` subsumes both binary joins (`⊔`) and ascending chain suprema (`ωSup`),
we need only two compatibility axioms: `inf_congr` and `σSup_congr`.

## Ordering convention

`SigmaSublocale α` is ordered as **sublocales** (Simpson's convention, MRS §3):
`Y ≤ Z` iff `Y` is a smaller sublocale, equivalently `Z.rel ⊆ Y.rel` (Y identifies
more pairs, i.e., `Y`'s congruence is coarser).

- `⊤` = identity congruence = largest sublocale (the whole space)
- `⊥` = total congruence = smallest sublocale (empty)
- `⊔` = intersection of congruences = join of sublocales
- `⊓` = generated congruence from union = meet of sublocales
- `sSup` = arbitrary intersection = arbitrary join of sublocales
- `sInf` = arbitrary generated congruence = arbitrary meet of sublocales

This ordering is the **dual** of the universal-algebra "congruence lattice ordered
by inclusion" convention (used by Manuell, Picado-Pultr, Johnstone). Manuell's
Cor 2.52 (congruence lattice is a frame, inclusion-ordered) translates here to
`Order.Coframe (SigmaSublocale α)` — proved as `sup_sInf` below.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Definition 3.6
* [G. Manuell, *Congruence frames of frames and κ-frames*][manuell2015] (dual order)
-/

universe u

/-- A σ-congruence on a σ-frame is an equivalence relation compatible with `⊓` and `σSup`.
This presents a σ-sublocale (Simpson, Definition 3.6). -/
structure SigmaSublocale (α : Type u) [SigmaFrame α] where
  rel : α → α → Prop
  equiv : Equivalence rel
  inf_congr {a a' b b'} : rel a a' → rel b b' → rel (a ⊓ b) (a' ⊓ b')
  σSup_congr {f g : ℕ → α} : (∀ i, rel (f i) (g i)) →
    rel (SigmaCompleteLattice.σSup f) (SigmaCompleteLattice.σSup g)

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- Notation: `a ≡ b [σmod Y]` means `Y.rel a b`, i.e., `a` and `b` agree on the
σ-sublocale `Y`. The `σmod` distinguishes from other modular congruence notations. -/
scoped notation:50 a " ≡ " b " [σmod " Y "]" => SigmaSublocale.rel Y a b

theorem refl (Y : SigmaSublocale α) (a : α) : a ≡ a [σmod Y] := Y.equiv.refl a

theorem symm (Y : SigmaSublocale α) {a b : α} (h : a ≡ b [σmod Y]) : b ≡ a [σmod Y] :=
  Y.equiv.symm h

theorem trans (Y : SigmaSublocale α) {a b c : α} (h₁ : a ≡ b [σmod Y]) (h₂ : b ≡ c [σmod Y]) :
    a ≡ c [σmod Y] :=
  Y.equiv.trans h₁ h₂

def toSetoid (Y : SigmaSublocale α) : Setoid α where
  r := Y.rel
  iseqv := Y.equiv

theorem sup_congr (Y : SigmaSublocale α) {a a' b b'}
    (ha : a ≡ a' [σmod Y]) (hb : b ≡ b' [σmod Y]) :
    a ⊔ b ≡ a' ⊔ b' [σmod Y] := by
  rw [SigmaCompleteLattice.sup_eq_σSup a b, SigmaCompleteLattice.sup_eq_σSup a' b']
  apply Y.σSup_congr; intro i
  match i with | 0 => exact ha | _ + 1 => exact hb

/-! ### Ordering -/

instance : LE (SigmaSublocale α) where
  le Y Z := ∀ a b, Z.rel a b → Y.rel a b

@[ext]
theorem ext {Y Z : SigmaSublocale α} (h : ∀ a b, Y.rel a b ↔ Z.rel a b) : Y = Z := by
  have : Y.rel = Z.rel := funext fun a => funext fun b => propext (h a b)
  cases Y; cases Z; congr

instance : PartialOrder (SigmaSublocale α) where
  le_refl _ _ _ h := h
  le_trans _ _ _ hYZ hZW a b hW := hYZ a b (hZW a b hW)
  le_antisymm _ _ h₁ h₂ := ext fun a b => ⟨h₂ a b, h₁ a b⟩

/-! ### Distinguished σ-sublocales -/

def total : SigmaSublocale α where
  rel := Eq
  equiv := eq_equivalence
  inf_congr h₁ h₂ := congrArg₂ (· ⊓ ·) h₁ h₂
  σSup_congr h := congrArg _ (funext h)

def empty : SigmaSublocale α where
  rel _ _ := True
  equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  inf_congr _ _ := trivial
  σSup_congr _ := trivial

instance : Top (SigmaSublocale α) where top := total
instance : Bot (SigmaSublocale α) where bot := empty

instance : OrderTop (SigmaSublocale α) where
  le_top Y := fun _ _ h => h ▸ Y.refl _

instance : OrderBot (SigmaSublocale α) where
  bot_le _ := fun _ _ _ => trivial

instance : BoundedOrder (SigmaSublocale α) := BoundedOrder.mk

/-! ### Open and closed σ-sublocales (Simpson, Definition 3.8) -/

def openSub (W : α) : SigmaSublocale α where
  rel U V := U ⊓ W = V ⊓ W
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} (ha : a ⊓ W = a' ⊓ W) (hb : b ⊓ W = b' ⊓ W) := by
    show (a ⊓ b) ⊓ W = (a' ⊓ b') ⊓ W
    have lhs : (a ⊓ b) ⊓ W = (a ⊓ W) ⊓ (b ⊓ W) := by rw [inf_inf_inf_comm, inf_idem]
    have rhs : (a' ⊓ b') ⊓ W = (a' ⊓ W) ⊓ (b' ⊓ W) := by rw [inf_inf_inf_comm, inf_idem]
    rw [lhs, ha, hb, ← rhs]
  σSup_congr {f g} (h : ∀ i, f i ⊓ W = g i ⊓ W) := by
    show SigmaCompleteLattice.σSup f ⊓ W = SigmaCompleteLattice.σSup g ⊓ W
    rw [SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq]
    exact congrArg _ (funext h)

def closedSub (W : α) : SigmaSublocale α where
  rel U V := U ⊔ W = V ⊔ W
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} (ha : a ⊔ W = a' ⊔ W) (hb : b ⊔ W = b' ⊔ W) := by
    show (a ⊓ b) ⊔ W = (a' ⊓ b') ⊔ W
    rw [sup_inf_right a b W, ha, hb, ← sup_inf_right a' b' W]
  σSup_congr {f g} (h : ∀ i, f i ⊔ W = g i ⊔ W) := by
    show SigmaCompleteLattice.σSup f ⊔ W = SigmaCompleteLattice.σSup g ⊔ W
    rw [SigmaCompleteLattice.σSup_sup_eq, SigmaCompleteLattice.σSup_sup_eq]
    exact congrArg _ (funext h)

/-! ### Join of σ-congruences -/

instance : Max (SigmaSublocale α) where
  max Y Z := {
    rel := fun a b => Y.rel a b ∧ Z.rel a b
    equiv := ⟨fun a => ⟨Y.refl a, Z.refl a⟩,
              fun ⟨h₁, h₂⟩ => ⟨Y.symm h₁, Z.symm h₂⟩,
              fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨Y.trans h₁ h₃, Z.trans h₂ h₄⟩⟩
    inf_congr := fun h₁ h₂ => ⟨Y.inf_congr h₁.1 h₂.1, Z.inf_congr h₁.2 h₂.2⟩
    σSup_congr := fun h => ⟨Y.σSup_congr (fun i => (h i).1), Z.σSup_congr (fun i => (h i).2)⟩
  }

@[simp] theorem sup_rel (Y Z : SigmaSublocale α) (a b : α) :
    a ≡ b [σmod Y ⊔ Z] ↔ a ≡ b [σmod Y] ∧ a ≡ b [σmod Z] := Iff.rfl

/-! ### Complementarity (Simpson, Proposition 3.9) -/

/-- In a distributive lattice, `U ⊓ W = V ⊓ W ∧ U ⊔ W = V ⊔ W → U = V`. -/
theorem eq_of_inf_eq_sup_eq {α : Type u} [DistribLattice α] {U V W : α}
    (hinf : U ⊓ W = V ⊓ W) (hsup : U ⊔ W = V ⊔ W) : U = V := by
  have h1 : U = U ⊓ (U ⊔ W) := (inf_sup_self (a := U) (b := W)).symm
  have h2 : V = V ⊓ (V ⊔ W) := (inf_sup_self (a := V) (b := W)).symm
  calc U = U ⊓ (U ⊔ W) := h1
    _ = U ⊓ (V ⊔ W) := by rw [hsup]
    _ = (U ⊓ V) ⊔ (U ⊓ W) := inf_sup_left U V W
    _ = (U ⊓ V) ⊔ (V ⊓ W) := by rw [hinf]
    _ = (V ⊓ U) ⊔ (V ⊓ W) := by rw [inf_comm U V]
    _ = V ⊓ (U ⊔ W) := (inf_sup_left V U W).symm
    _ = V ⊓ (V ⊔ W) := by rw [hsup]
    _ = V := h2.symm

/-- **Prop 3.9.1, join direction**: `⊤ ≤ openSub W ⊔ closedSub W`.
If `U ⊓ W = V ⊓ W` and `U ⊔ W = V ⊔ W` then `U = V`. -/
theorem top_le_openSub_sup_closedSub (W : α) : ⊤ ≤ openSub W ⊔ closedSub W :=
  fun _ _ hab => eq_of_inf_eq_sup_eq hab.1 hab.2

/-- **Prop 3.9.1, join direction (converse)**: `openSub W ⊔ closedSub W ≤ ⊤`. Trivial. -/
theorem openSub_sup_closedSub_le_top (W : α) : openSub W ⊔ closedSub W ≤ ⊤ :=
  fun _ _ (hab : _ = _) => ⟨congrArg (· ⊓ W) hab, congrArg (· ⊔ W) hab⟩

/-- **Prop 3.9.1, meet direction**: any congruence coarser than both `openSub W` and
`closedSub W` identifies all elements.

Proof: connect any `U` to `⊤` via `U ~closed~ (U ⊔ W) ~open~ ⊤`, using:
- `U ⊔ W = (U ⊔ W) ⊔ W` (closed congruence)
- `(U ⊔ W) ⊓ W = W = ⊤ ⊓ W` (open congruence) -/
theorem openSub_inf_closedSub (W : α)
    (Y : SigmaSublocale α) (hopen : Y ≤ openSub W) (hclosed : Y ≤ closedSub W)
    (U V : α) : U ≡ V [σmod Y] := by
  -- U ~closed~ (U ⊔ W): closedSub says U ⊔ W = (U ⊔ W) ⊔ W
  have hc_U : U ≡ U ⊔ W [σmod closedSub W] := by
    change U ⊔ W = (U ⊔ W) ⊔ W; rw [sup_assoc, sup_idem]
  have ho_U : U ⊔ W ≡ ⊤ [σmod openSub W] := by
    change (U ⊔ W) ⊓ W = ⊤ ⊓ W; simp
  have hc_V : V ≡ V ⊔ W [σmod closedSub W] := by
    change V ⊔ W = (V ⊔ W) ⊔ W; rw [sup_assoc, sup_idem]
  have ho_V : V ⊔ W ≡ ⊤ [σmod openSub W] := by
    change (V ⊔ W) ⊓ W = ⊤ ⊓ W; simp
  -- Lift to Y via hclosed/hopen, then chain: U ~ (U ⊔ W) ~ ⊤ ~ (V ⊔ W) ~ V
  have hU1 : U ≡ U ⊔ W [σmod Y] := hclosed _ _ hc_U
  have hU2 : U ⊔ W ≡ ⊤ [σmod Y] := hopen _ _ ho_U
  have hV1 : V ≡ V ⊔ W [σmod Y] := hclosed _ _ hc_V
  have hV2 : V ⊔ W ≡ ⊤ [σmod Y] := hopen _ _ ho_V
  exact Y.trans (Y.trans hU1 hU2) (Y.trans (Y.symm hV2) (Y.symm hV1))

/-! ### Proposition 3.9.2: `openSub` preserves structure -/

/-- `openSub` is order-preserving. -/
theorem openSub_mono {W₁ W₂ : α} (h : W₁ ≤ W₂) : openSub W₁ ≤ openSub W₂ := by
  intro U V (hUV : U ⊓ W₂ = V ⊓ W₂)
  change U ⊓ W₁ = V ⊓ W₁
  calc U ⊓ W₁ = U ⊓ (W₂ ⊓ W₁) := by rw [inf_eq_right.mpr h]
    _ = (U ⊓ W₂) ⊓ W₁ := by rw [inf_assoc]
    _ = (V ⊓ W₂) ⊓ W₁ := by rw [hUV]
    _ = V ⊓ (W₂ ⊓ W₁) := by rw [inf_assoc]
    _ = V ⊓ W₁ := by rw [inf_eq_right.mpr h]

/-- `openSub` reflects order: `openSub W₁ ≤ openSub W₂ ↔ W₁ ≤ W₂`. -/
theorem openSub_le_openSub_iff {W₁ W₂ : α} : openSub W₁ ≤ openSub W₂ ↔ W₁ ≤ W₂ := by
  constructor
  · intro h
    -- Take a = ⊤, b = W₂: they agree mod W₂ trivially
    have h1 : (openSub W₂).rel ⊤ W₂ := by show ⊤ ⊓ W₂ = W₂ ⊓ W₂; simp
    -- By h: they agree mod W₁ too: W₁ = W₂ ⊓ W₁
    have h2 := h _ _ h1
    show W₁ ≤ W₂
    change ⊤ ⊓ W₁ = W₂ ⊓ W₁ at h2
    simp only [top_inf_eq] at h2
    -- h2 : W₁ = W₂ ⊓ W₁
    exact h2.le.trans inf_le_left
  · exact openSub_mono

theorem openSub_top_le : openSub (⊤ : α) ≤ ⊤ := by
  intro a b (hab : a = b)
  change a ⊓ ⊤ = b ⊓ ⊤; simp [hab]

theorem le_openSub_top : ⊤ ≤ openSub (⊤ : α) := by
  intro a b (h : a ⊓ ⊤ = b ⊓ ⊤); simp only [inf_top_eq] at h; exact h

/-- `openSub ⊤ = ⊤`: the open sublocale of all of `X` is `X` itself. -/
@[simp] theorem openSub_top : openSub (⊤ : α) = ⊤ :=
  le_antisymm openSub_top_le le_openSub_top

theorem openSub_bot_le : ⊥ ≤ openSub (⊥ : α) := by
  intro a b _; trivial

theorem le_openSub_bot : openSub (⊥ : α) ≤ ⊥ := fun _ _ _ =>
  show _ ⊓ ⊥ = _ ⊓ ⊥ by simp

/-- `openSub ⊥ = ⊥`: the open sublocale of the empty open is the empty sublocale. -/
@[simp] theorem openSub_bot : openSub (⊥ : α) = ⊥ :=
  le_antisymm le_openSub_bot openSub_bot_le

-- Prop 3.9.2: openSub preserves joins and (in a suitable sense) meets.
--
-- Key facts (from analysis with ChatGPT research):
-- • θ_{W₁} ∩ θ_{W₂} = θ_{W₁ ⊔ W₂}  (intersection of congruences = congruence of join)
-- • θ_{W₁ ⊓ W₂} = θ_{W₁} ∘ θ_{W₂}  (relational composition, NOT intersection)
--
-- In our SigmaSublocale ordering, joins in S(X) = ⊔ = intersection of congruences.
-- So "openSub preserves countable joins" means openSub (σSup f) ↔ ⊔ᵢ openSub (f i).
-- And "openSub preserves finite meets" involves relational composition, not our ⊔.

/-- `openSub` preserves `⊔`: `openSub (W₁ ⊔ W₂)` and `openSub W₁ ⊔ openSub W₂` coincide.

This is the correct join-preservation result (Prop 3.9.2). The congruence for `W₁ ⊔ W₂`
is exactly the intersection of the congruences for `W₁` and `W₂`. -/
theorem openSub_sup_le (W₁ W₂ : α) :
    openSub (W₁ ⊔ W₂) ≤ openSub W₁ ⊔ openSub W₂ := by
  -- Need: U ⊓ W₁ = V ⊓ W₁ ∧ U ⊓ W₂ = V ⊓ W₂ → U ⊓ (W₁ ⊔ W₂) = V ⊓ (W₁ ⊔ W₂)
  intro U V ⟨h₁, h₂⟩
  change U ⊓ (W₁ ⊔ W₂) = V ⊓ (W₁ ⊔ W₂)
  rw [inf_sup_left, h₁, h₂, ← inf_sup_left]

theorem le_openSub_sup (W₁ W₂ : α) :
    openSub W₁ ⊔ openSub W₂ ≤ openSub (W₁ ⊔ W₂) := by
  intro U V (h : U ⊓ (W₁ ⊔ W₂) = V ⊓ (W₁ ⊔ W₂))
  refine ⟨?_, ?_⟩ <;> change _ ⊓ _ = _ ⊓ _
  · -- U ⊓ W₁ = V ⊓ W₁: from h, use openSub_mono (le_sup_left)
    exact openSub_mono le_sup_left U V h
  · -- U ⊓ W₂ = V ⊓ W₂: from h, use openSub_mono (le_sup_right)
    exact openSub_mono le_sup_right U V h

/-- `openSub (W₁ ⊓ W₂) ≤ openSub W₁ ⊔ openSub W₂`: if `U` agrees with `V` on
both `W₁` and `W₂` separately, it agrees on `W₁ ⊓ W₂`.

Note: the converse does NOT hold in general. `θ_{W₁ ⊓ W₂}` corresponds to
relational composition `θ_{W₁} ∘ θ_{W₂}`, not intersection. -/
theorem openSub_inf_le_sup (W₁ W₂ : α) :
    openSub (W₁ ⊓ W₂) ≤ openSub W₁ ⊔ openSub W₂ := by
  intro U V ⟨h₁, h₂⟩
  change U ⊓ (W₁ ⊓ W₂) = V ⊓ (W₁ ⊓ W₂)
  calc U ⊓ (W₁ ⊓ W₂) = (U ⊓ W₁) ⊓ (U ⊓ W₂) := by rw [inf_inf_inf_comm, inf_idem]
    _ = (V ⊓ W₁) ⊓ (V ⊓ W₂) := by rw [h₁, h₂]
    _ = V ⊓ (W₁ ⊓ W₂) := by rw [inf_inf_inf_comm, inf_idem]

/-! ### Proposition 3.9.3: `closedSub` reverses order -/

/-- `closedSub` is order-reversing. -/
theorem closedSub_anti {W₁ W₂ : α} (h : W₁ ≤ W₂) : closedSub W₂ ≤ closedSub W₁ := by
  intro U V (hUV : U ⊔ W₁ = V ⊔ W₁)
  change U ⊔ W₂ = V ⊔ W₂
  calc U ⊔ W₂ = U ⊔ (W₁ ⊔ W₂) := by rw [sup_eq_right.mpr h]
    _ = (U ⊔ W₁) ⊔ W₂ := by rw [sup_assoc]
    _ = (V ⊔ W₁) ⊔ W₂ := by rw [hUV]
    _ = V ⊔ (W₁ ⊔ W₂) := by rw [sup_assoc]
    _ = V ⊔ W₂ := by rw [sup_eq_right.mpr h]

/-- `closedSub` preserves `⊓`: `closedSub (W₁ ⊓ W₂)` and `closedSub W₁ ⊔ closedSub W₂` coincide.

By duality with `openSub_sup`: the closed congruence for `W₁ ⊓ W₂` is the intersection
of the closed congruences for `W₁` and `W₂`. -/
theorem closedSub_inf_le (W₁ W₂ : α) :
    closedSub (W₁ ⊓ W₂) ≤ closedSub W₁ ⊔ closedSub W₂ := by
  intro U V ⟨h₁, h₂⟩
  change U ⊔ (W₁ ⊓ W₂) = V ⊔ (W₁ ⊓ W₂)
  rw [sup_inf_left, h₁, h₂, ← sup_inf_left]

theorem le_closedSub_inf (W₁ W₂ : α) :
    closedSub W₁ ⊔ closedSub W₂ ≤ closedSub (W₁ ⊓ W₂) := by
  intro U V (h : U ⊔ (W₁ ⊓ W₂) = V ⊔ (W₁ ⊓ W₂))
  refine ⟨?_, ?_⟩ <;> change _ ⊔ _ = _ ⊔ _
  · exact closedSub_anti inf_le_left U V h
  · exact closedSub_anti inf_le_right U V h

/-- `closedSub` sends `⊔` in O(X) to `⊔` in `SigmaSublocale` (one direction). -/
theorem closedSub_sup_ge (W₁ W₂ U V : α)
    (h₁ : U ≡ V [σmod closedSub W₁]) (h₂ : U ≡ V [σmod closedSub W₂]) :
    U ≡ V [σmod closedSub (W₁ ⊔ W₂)] := by
  change U ⊔ (W₁ ⊔ W₂) = V ⊔ (W₁ ⊔ W₂)
  calc U ⊔ (W₁ ⊔ W₂) = (U ⊔ W₁) ⊔ (U ⊔ W₂) := by rw [sup_sup_sup_comm, sup_idem]
    _ = (V ⊔ W₁) ⊔ (V ⊔ W₂) := by rw [h₁, h₂]
    _ = V ⊔ (W₁ ⊔ W₂) := by rw [sup_sup_sup_comm, sup_idem]

/-! ### Indexed join (σSup) on SigmaSublocale

The join of a countable family of σ-congruences is their pointwise intersection:
`(⨆σ_i Y_i).rel a b ↔ ∀ i, (Y_i).rel a b`.

In the sublocale ordering (finer congruence = larger sublocale), intersection
of congruences = join of sublocales. -/

/-- Indexed join of σ-congruences: the intersection of all relations. -/
def iSup (Y : ℕ → SigmaSublocale α) : SigmaSublocale α where
  rel a b := ∀ i, (Y i).rel a b
  equiv := ⟨fun a i => (Y i).refl a,
            fun h i => (Y i).symm (h i),
            fun h₁ h₂ i => (Y i).trans (h₁ i) (h₂ i)⟩
  inf_congr h₁ h₂ := fun i => (Y i).inf_congr (h₁ i) (h₂ i)
  σSup_congr h := fun i => (Y i).σSup_congr (fun j => h j i)

@[simp] theorem iSup_rel (Y : ℕ → SigmaSublocale α) (a b : α) :
    a ≡ b [σmod SigmaSublocale.iSup Y] ↔ ∀ i, a ≡ b [σmod Y i] := Iff.rfl

theorem le_iSup (Y : ℕ → SigmaSublocale α) (i : ℕ) : Y i ≤ SigmaSublocale.iSup Y :=
  fun _ _ h => h i

theorem iSup_le (Y : ℕ → SigmaSublocale α) (Z : SigmaSublocale α) (h : ∀ i, Y i ≤ Z) :
    SigmaSublocale.iSup Y ≤ Z :=
  fun a b hab i => h i a b hab

/-! ### Proposition 3.9.2: `openSub` preserves countable joins

`openSub (σSup f) = ⨆σ_i openSub (f i)`: the open congruence for the countable
join equals the intersection of the individual open congruences.

- `≤` direction: `openSub_mono` gives `openSub (f i) ≤ openSub (σSup f)` for each `i`.
- `≥` direction: the σ-distributive law `a ⊓ σSup f = σSup (a ⊓ f ·)` converts
  pointwise agreement to agreement on the join.
-/

/-- `≤` direction: if `∀ i, U ⊓ f i = V ⊓ f i` then `U ⊓ σSup f = V ⊓ σSup f`. -/
theorem openSub_σSup_le (f : ℕ → α) :
    openSub (SigmaCompleteLattice.σSup f) ≤ SigmaSublocale.iSup (openSub ∘ f) := by
  intro U V h
  -- h : ∀ i, U ⊓ f i = V ⊓ f i; goal: U ⊓ σSup f = V ⊓ σSup f
  change U ⊓ SigmaCompleteLattice.σSup f = V ⊓ SigmaCompleteLattice.σSup f
  rw [SigmaFrame.inf_σSup_eq, SigmaFrame.inf_σSup_eq]
  exact congrArg _ (funext h)

/-- `≥` direction: `openSub_mono` gives each `openSub (f i) ≤ openSub (σSup f)`. -/
theorem le_openSub_σSup (f : ℕ → α) :
    SigmaSublocale.iSup (openSub ∘ f) ≤ openSub (SigmaCompleteLattice.σSup f) :=
  SigmaSublocale.iSup_le _ _ (fun i => openSub_mono (SigmaCompleteLattice.le_σSup f i))

/-- **Prop 3.9.2**: `openSub` preserves σSup. -/
theorem openSub_σSup (f : ℕ → α) :
    openSub (SigmaCompleteLattice.σSup f) = SigmaSublocale.iSup (openSub ∘ f) :=
  le_antisymm (openSub_σSup_le f) (le_openSub_σSup f)

/-! ### Prop 3.9.2 continued: `openSub` preserves ⊔ (equality) -/

theorem openSub_sup (W₁ W₂ : α) :
    openSub (W₁ ⊔ W₂) = openSub W₁ ⊔ openSub W₂ :=
  le_antisymm (openSub_sup_le W₁ W₂) (le_openSub_sup W₁ W₂)

/-! ### Prop 3.9.3: `closedSub` sends ⊓ to ⊔ and σSup to meets -/

/-- `closedSub` preserves `⊓` (equality). -/
theorem closedSub_inf (W₁ W₂ : α) :
    closedSub (W₁ ⊓ W₂) = closedSub W₁ ⊔ closedSub W₂ :=
  le_antisymm (closedSub_inf_le W₁ W₂) (le_closedSub_inf W₁ W₂)

/-- **Prop 3.9.3 (σSup direction)**: `closedSub (σSup f)` is the infimum (meet) of
all `closedSub (f i)` in `S(X)`. That is, it's the largest σ-congruence that is
finer than every `closedSub (f i)`.

We prove the universal property directly:
1. `closedSub (σSup f) ≤ closedSub (f i)` for each `i` (by `closedSub_anti`).
2. Any `Z` with `Z ≤ closedSub (f i)` for all `i` satisfies `Z ≤ closedSub (σSup f)`.

The key step in (2): from `Z ≤ closedSub (f i)`, we get `Z.rel U (U ⊔ f i)` for each `i`.
By `Z.σSup_congr` on `const U` vs `U ⊔ f ·`, we get `Z.rel U (U ⊔ σSup f)`.
Symmetrically for `V`, then transitivity with `U ⊔ σSup f = V ⊔ σSup f` gives `Z.rel U V`.
-/
theorem closedSub_σSup_le (f : ℕ → α) (i : ℕ) :
    closedSub (SigmaCompleteLattice.σSup f) ≤ closedSub (f i) :=
  closedSub_anti (SigmaCompleteLattice.le_σSup f i)

theorem le_closedSub_σSup (f : ℕ → α) (Z : SigmaSublocale α)
    (hZ : ∀ i, Z ≤ closedSub (f i)) :
    Z ≤ closedSub (SigmaCompleteLattice.σSup f) := by
  intro U V hUV
  -- hUV : U ⊔ σSup f = V ⊔ σSup f
  -- Step 1: U ≡ U ⊔ f i [σmod Z] for each i
  have hU : ∀ i, U ≡ U ⊔ f i [σmod Z] := fun i =>
    hZ i U (U ⊔ f i) (by change U ⊔ f i = (U ⊔ f i) ⊔ f i; rw [sup_assoc, sup_idem])
  -- Step 2: U ≡ U ⊔ σSup f [σmod Z] by σSup_congr on const U vs (U ⊔ f ·)
  have hU_sup : U ≡ U ⊔ SigmaCompleteLattice.σSup f [σmod Z] := by
    have h := Z.σSup_congr (f := fun _ => U) (g := fun i => U ⊔ f i) hU
    rwa [SigmaCompleteLattice.σSup_const, ← SigmaCompleteLattice.sup_σSup_eq] at h
  -- Step 3: similarly V ≡ V ⊔ σSup f [σmod Z]
  have hV : ∀ i, V ≡ V ⊔ f i [σmod Z] := fun i =>
    hZ i V (V ⊔ f i) (by change V ⊔ f i = (V ⊔ f i) ⊔ f i; rw [sup_assoc, sup_idem])
  have hV_sup : V ≡ V ⊔ SigmaCompleteLattice.σSup f [σmod Z] := by
    have h := Z.σSup_congr (f := fun _ => V) (g := fun i => V ⊔ f i) hV
    rwa [SigmaCompleteLattice.σSup_const, ← SigmaCompleteLattice.sup_σSup_eq] at h
  -- Step 4: chain U ~ (U ⊔ σSup f) = (V ⊔ σSup f) ~ V
  exact Z.trans hU_sup (hUV ▸ Z.symm hV_sup)

/-- **Prop 3.9.3**: `closedSub (σSup f)` is the greatest lower bound of `closedSub (f i)`.
This is the infimum (meet) in `S(X)`, without needing a general meet construction. -/
theorem closedSub_σSup_isGLB (f : ℕ → α) :
    IsGLB {Y | ∃ i, Y = closedSub (f i)} (closedSub (SigmaCompleteLattice.σSup f)) := by
  constructor
  · intro Y ⟨i, hi⟩; rw [hi]; exact closedSub_σSup_le f i
  · intro Z hZ; exact le_closedSub_σSup f Z (fun i => hZ ⟨i, rfl⟩)

/-! ## Generated σ-congruence and indexed meet (Inf)

The *generated σ-congruence* from a family of relations is the smallest
σ-congruence containing all of them. This is built as an inductive type
with constructors for each closure operation (reflexivity, symmetry,
transitivity, inf-compatibility, σSup-compatibility).

The indexed meet `iInf Y` of σ-congruences is the generated σ-congruence
from the union of all `(Y i).rel`. In the sublocale ordering, this is the
greatest lower bound (largest sublocale contained in all `Y i`).
-/

/-- The generated σ-congruence relation from a family of relations.
This is the inductive closure under equivalence and congruence axioms. -/
inductive GeneratedRel (rels : ℕ → α → α → Prop) : α → α → Prop
  | base (i : ℕ) {a b : α} : rels i a b → GeneratedRel rels a b
  | refl (a : α) : GeneratedRel rels a a
  | symm {a b : α} : GeneratedRel rels a b → GeneratedRel rels b a
  | trans {a b c : α} : GeneratedRel rels a b → GeneratedRel rels b c →
      GeneratedRel rels a c
  | inf_congr {a a' b b' : α} : GeneratedRel rels a a' → GeneratedRel rels b b' →
      GeneratedRel rels (a ⊓ b) (a' ⊓ b')
  | σSup_congr {f g : ℕ → α} : (∀ i, GeneratedRel rels (f i) (g i)) →
      GeneratedRel rels (SigmaCompleteLattice.σSup f) (SigmaCompleteLattice.σSup g)

/-- The indexed meet of σ-congruences: the generated σ-congruence from all relations. -/
def iInf (Y : ℕ → SigmaSublocale α) : SigmaSublocale α where
  rel := GeneratedRel (fun i => (Y i).rel)
  equiv := ⟨GeneratedRel.refl, GeneratedRel.symm, GeneratedRel.trans⟩
  inf_congr := GeneratedRel.inf_congr
  σSup_congr := GeneratedRel.σSup_congr

@[simp] theorem iInf_rel (Y : ℕ → SigmaSublocale α) (a b : α) :
    a ≡ b [σmod SigmaSublocale.iInf Y] ↔ GeneratedRel (fun i => (Y i).rel) a b := Iff.rfl

/-- Each `Y i` is coarser than the meet (its relation is contained). -/
theorem iInf_le (Y : ℕ → SigmaSublocale α) (i : ℕ) : SigmaSublocale.iInf Y ≤ Y i :=
  fun _ _ h => GeneratedRel.base i h

/-- The meet is the greatest lower bound: any `Z` coarser than all `Y i` is coarser
than the meet. Proof by induction on `GeneratedRel`. -/
theorem le_iInf (Y : ℕ → SigmaSublocale α) (Z : SigmaSublocale α) (h : ∀ i, Z ≤ Y i) :
    Z ≤ SigmaSublocale.iInf Y := by
  intro a b hab
  induction hab with
  | base i hr => exact h i _ _ hr
  | refl => exact Z.refl _
  | symm _ ih => exact Z.symm ih
  | trans _ _ ih₁ ih₂ => exact Z.trans ih₁ ih₂
  | inf_congr _ _ ih₁ ih₂ => exact Z.inf_congr ih₁ ih₂
  | σSup_congr _ ih => exact Z.σSup_congr ih

/-- The meet is the infimum (GLB). -/
theorem iInf_isGLB (Y : ℕ → SigmaSublocale α) :
    IsGLB {Z | ∃ i, Z = Y i} (SigmaSublocale.iInf Y) := by
  constructor
  · intro Z ⟨i, hi⟩; rw [hi]; exact iInf_le Y i
  · intro Z hZ; exact le_iInf Y Z (fun i => hZ ⟨i, rfl⟩)

/-! ### Binary meet -/

instance : Min (SigmaSublocale α) where
  min Y Z := SigmaSublocale.iInf (fun | 0 => Y | _ + 1 => Z)

instance : Lattice (SigmaSublocale α) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := fun _ _ h => h.1
  le_sup_right _ _ := fun _ _ h => h.2
  sup_le _ _ _ h₁ h₂ := fun _ _ h => ⟨h₁ _ _ h, h₂ _ _ h⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := iInf_le _ 0
  inf_le_right _ _ := iInf_le _ 1
  le_inf W _ _ hY hZ := le_iInf _ W (fun | 0 => hY | _ + 1 => hZ)

/-! ## Complete lattice structure on S(X)

S(X) is a complete lattice: arbitrary joins and meets exist.
- Arbitrary joins = pointwise intersection of congruences
- Arbitrary meets = generated congruence from union of relations

This generalizes the ℕ-indexed `iSup`/`iInf` to arbitrary sets. -/

/-- Arbitrary join of σ-congruences: the intersection of all relations in the set. -/
def sSup (S : Set (SigmaSublocale α)) : SigmaSublocale α where
  rel a b := ∀ Y ∈ S, Y.rel a b
  equiv := ⟨fun a Y _ => Y.refl a,
            fun h Y hY => Y.symm (h Y hY),
            fun h₁ h₂ Y hY => Y.trans (h₁ Y hY) (h₂ Y hY)⟩
  inf_congr h₁ h₂ := fun Y hY => Y.inf_congr (h₁ Y hY) (h₂ Y hY)
  σSup_congr h := fun Y hY => Y.σSup_congr (fun i => h i Y hY)

theorem le_sSup {S : Set (SigmaSublocale α)} {Y : SigmaSublocale α} (hY : Y ∈ S) :
    Y ≤ sSup S :=
  fun _ _ h => h Y hY

theorem sSup_le {S : Set (SigmaSublocale α)} {Z : SigmaSublocale α} (h : ∀ Y ∈ S, Y ≤ Z) :
    sSup S ≤ Z :=
  fun a b hab Y hY => h Y hY a b hab

/-- The generated σ-congruence from an arbitrary set of relations.
Generalizes `GeneratedRel` from ℕ-indexed to Set-indexed. -/
inductive GeneratedRelSet (rels : Set (α → α → Prop)) : α → α → Prop
  | base {r : α → α → Prop} (hr : r ∈ rels) {a b : α} :
      r a b → GeneratedRelSet rels a b
  | refl (a : α) : GeneratedRelSet rels a a
  | symm {a b : α} : GeneratedRelSet rels a b → GeneratedRelSet rels b a
  | trans {a b c : α} : GeneratedRelSet rels a b →
      GeneratedRelSet rels b c → GeneratedRelSet rels a c
  | inf_congr {a a' b b' : α} : GeneratedRelSet rels a a' →
      GeneratedRelSet rels b b' → GeneratedRelSet rels (a ⊓ b) (a' ⊓ b')
  | σSup_congr {f g : ℕ → α} :
      (∀ i, GeneratedRelSet rels (f i) (g i)) →
      GeneratedRelSet rels (SigmaCompleteLattice.σSup f)
        (SigmaCompleteLattice.σSup g)

/-- Arbitrary meet of σ-congruences: the generated congruence from all relations. -/
def sInf (S : Set (SigmaSublocale α)) : SigmaSublocale α where
  rel := GeneratedRelSet {r | ∃ Y ∈ S, r = Y.rel}
  equiv := ⟨GeneratedRelSet.refl, GeneratedRelSet.symm, GeneratedRelSet.trans⟩
  inf_congr := GeneratedRelSet.inf_congr
  σSup_congr := GeneratedRelSet.σSup_congr

theorem sInf_le {S : Set (SigmaSublocale α)} {Y : SigmaSublocale α} (hY : Y ∈ S) :
    sInf S ≤ Y :=
  fun _ _ h => GeneratedRelSet.base (Set.mem_setOf.mpr ⟨Y, hY, rfl⟩) h

theorem le_sInf {S : Set (SigmaSublocale α)} {Z : SigmaSublocale α}
    (h : ∀ Y ∈ S, Z ≤ Y) :
    Z ≤ sInf S := by
  intro a b hab
  induction hab with
  | @base r hr _ _ hab =>
    obtain ⟨W, hW, rfl⟩ := Set.mem_setOf.mp hr
    exact h W hW _ _ hab
  | refl => exact Z.refl _
  | symm _ ih => exact Z.symm ih
  | trans _ _ ih₁ ih₂ => exact Z.trans ih₁ ih₂
  | inf_congr _ _ ih₁ ih₂ => exact Z.inf_congr ih₁ ih₂
  | σSup_congr _ ih => exact Z.σSup_congr ih

/-- `SigmaSublocale α` is a complete lattice: arbitrary joins and meets exist.
This reuses the existing `Lattice` and `BoundedOrder` instances. -/
instance : CompleteLattice (SigmaSublocale α) where
  sSup := sSup
  sInf := sInf
  isLUB_sSup _ := ⟨fun _ hY => le_sSup hY, fun _ h => sSup_le h⟩
  isGLB_sInf _ := ⟨fun _ hY => sInf_le hY, fun _ h => le_sInf h⟩

/-! ### Compatibility: ℕ-indexed ops vs CompleteLattice ops -/

/-- The ℕ-indexed join `iSup Y` equals the CompleteLattice join over the range. -/
theorem iSup_eq_sSup (Y : ℕ → SigmaSublocale α) :
    SigmaSublocale.iSup Y = SigmaSublocale.sSup (Set.range Y) := by
  apply SigmaSublocale.ext; intro a b; constructor
  · intro h Z hZ
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hZ; exact h i
  · intro h i; exact h (Y i) (Set.mem_range.mpr ⟨i, rfl⟩)

/-- The ℕ-indexed meet `iInf Y` equals the CompleteLattice meet over the range. -/
theorem iInf_eq_sInf (Y : ℕ → SigmaSublocale α) :
    SigmaSublocale.iInf Y = SigmaSublocale.sInf (Set.range Y) := by
  apply le_antisymm
  · apply SigmaSublocale.le_sInf
    intro Z hZ; obtain ⟨i, rfl⟩ := Set.mem_range.mp hZ; exact iInf_le Y i
  · apply le_iInf _ _
    intro i; exact SigmaSublocale.sInf_le (Set.mem_range.mpr ⟨i, rfl⟩)

/-- Binary join via `sSup`: `sSup {Y, Z} = Y ⊔ Z`. -/
theorem sSup_pair (Y Z : SigmaSublocale α) :
    SigmaSublocale.sSup {Y, Z} = Y ⊔ Z := by
  apply SigmaSublocale.ext; intro a b; simp only [sup_rel]; constructor
  · intro h; exact ⟨h Y (Set.mem_insert Y _),
      h Z (Set.mem_insert_iff.mpr (Or.inr rfl))⟩
  · intro ⟨hY, hZ⟩ W hW
    rcases Set.mem_insert_iff.mp hW with rfl | hW
    · exact hY
    · exact Set.mem_singleton_iff.mp hW ▸ hZ

/-- Binary meet via `sInf`: `sInf {Y, Z} = Y ⊓ Z`. -/
theorem sInf_pair (Y Z : SigmaSublocale α) :
    SigmaSublocale.sInf {Y, Z} = Y ⊓ Z := by
  apply le_antisymm
  · apply le_inf
    · exact SigmaSublocale.sInf_le (Set.mem_insert Y _)
    · exact SigmaSublocale.sInf_le (Set.mem_insert_iff.mpr (Or.inr rfl))
  · apply SigmaSublocale.le_sInf; intro W hW
    rcases Set.mem_insert_iff.mp hW with rfl | hW
    · exact inf_le_left
    · exact Set.mem_singleton_iff.mp hW ▸ inf_le_right

/-! ## Coframe distributivity (Proposition 3.7)

S(X) is a coframe: joins distribute over arbitrary meets.
`Y ⊔ iInf Z = iInf (fun i => Y ⊔ Z i)`

The ≤ direction (meet of joins refines join-of-meet) is straightforward by induction
on `GeneratedRel`, extracting both the `Y` part and the `GeneratedRel(Z)` part.

The ≥ direction uses `le_iInf`: `Y ⊔ iInf Z ≤ Y ⊔ Z i` for each `i` (since
`iInf Z ≤ Z i`), so `Y ⊔ iInf Z ≤ iInf (Y ⊔ Z ·)`.
-/

/-- ≤ direction of the coframe law: `Y ⊔ iInf Z ≤ iInf (Y ⊔ Z ·)`.

By `le_iInf`, reduce to `Y ⊔ iInf Z ≤ Y ⊔ Z i` for each `i`. This holds
because `iInf_le` gives `iInf Z ≤ Z i`. -/
theorem sup_iInf_le (Y : SigmaSublocale α) (Z : ℕ → SigmaSublocale α) :
    Y ⊔ iInf Z ≤ iInf (fun i => Y ⊔ Z i) :=
  le_iInf _ _ (fun i a b ⟨hy, hz⟩ => ⟨hy, (iInf_le Z i) a b hz⟩)

/-! ### Median and congruences

We use `SigmaFrame.median` (the majority term for distributive lattices) to prove the
≥ direction of the coframe law. The key insight: inducting on `GeneratedRel` with the
generalized statement
  `GeneratedRel(Z_i) a b → Y.rel x y → GeneratedRel(Y ∧ Z_i) (med x a y) (med x b y)`
makes the trans case work because `x` and `y` stay fixed. Specializing with `x = a,
y = b` (using `med(a,a,b) = a`, `med(a,b,b) = b`) gives the desired result. -/

open SigmaFrame (median median_self_left median_self_right median_self_outer
  median_inf_mid median_σSup_mid)

/-- A congruence relates `median x a y` to `median x b y` when it relates `a` to `b`. -/
theorem congr_median_mid (Y : SigmaSublocale α) (x y : α)
    {a b : α} (hab : a ≡ b [σmod Y]) : median x a y ≡ median x b y [σmod Y] :=
  Y.sup_congr (Y.sup_congr (Y.inf_congr (Y.refl x) hab) (Y.inf_congr hab (Y.refl y)))
    (Y.refl (x ⊓ y))

/-- A congruence relates `median x a y` to `y` when it relates `x` to `y`.
This follows because `median y a y = y` and the median is a congruence in
the outer arguments. -/
theorem congr_median_outer (Y : SigmaSublocale α) (a : α)
    {x y : α} (hxy : x ≡ y [σmod Y]) : median x a y ≡ y [σmod Y] := by
  have h : median x a y ≡ median y a y [σmod Y] :=
    Y.sup_congr (Y.sup_congr (Y.inf_congr hxy (Y.refl a)) (Y.refl (a ⊓ y)))
      (Y.inf_congr hxy (Y.refl y))
  rwa [median_self_outer] at h

/-- Key lemma: if `GeneratedRel(Z_i) a b`, then for any congruence `Y` with
`Y.rel x y`, the generated congruence from `Y ∩ Z_i` relates
`median(x, a, y)` to `median(x, b, y)`.

The median is a *majority term* for distributive lattices, which means it
satisfies `m(x,x,y) = x`, `m(x,y,x) = x`, `m(x,y,y) = y`. This is the
standard tool from universal algebra for proving congruence distributivity
(Jónsson's theorem). The `trans` case works because the outer arguments
`x, y` stay fixed while the middle argument varies along the chain. -/
private theorem generatedRel_median
    (Y : SigmaSublocale α) (Z : ℕ → SigmaSublocale α)
    {a b : α} (h : GeneratedRel (fun i => (Z i).rel) a b) :
    ∀ x y, x ≡ y [σmod Y] →
      GeneratedRel (fun i => (Y ⊔ Z i).rel) (median x a y) (median x b y) := by
  induction h with
  | base j hr =>
    intro x y hxy
    refine GeneratedRel.base j ⟨?_, congr_median_mid (Z j) x y hr⟩
    exact Y.trans (congr_median_outer Y _ hxy) (Y.symm (congr_median_outer Y _ hxy))
  | refl => intro _ _ _; exact GeneratedRel.refl _
  | symm _ ih => intro x y hxy; exact GeneratedRel.symm (ih x y hxy)
  | trans _ _ ih₁ ih₂ =>
    intro x y hxy; exact GeneratedRel.trans (ih₁ x y hxy) (ih₂ x y hxy)
  | inf_congr _ _ ih₁ ih₂ =>
    intro x y hxy
    rw [median_inf_mid, median_inf_mid]
    exact GeneratedRel.inf_congr (ih₁ x y hxy) (ih₂ x y hxy)
  | σSup_congr _ ih =>
    intro x y hxy
    rw [median_σSup_mid, median_σSup_mid]
    exact GeneratedRel.σSup_congr (fun i => ih i x y hxy)

/-- ≥ direction of the coframe law: `iInf (Y ⊔ Z ·) ≤ Y ⊔ iInf Z`.

From `Y.rel a b` and `GeneratedRel(Z_i.rel) a b`, we produce
`GeneratedRel(Y.rel ∧ (Z i).rel) a b` using the median term.

Apply `generatedRel_median` with `x = a, y = b` to get the result at
`(median a a b, median a b b) = (a, b)`. -/
theorem le_sup_iInf (Y : SigmaSublocale α) (Z : ℕ → SigmaSublocale α) :
    iInf (fun i => Y ⊔ Z i) ≤ Y ⊔ iInf Z := by
  intro a b ⟨hy, hz⟩
  have h : GeneratedRel (fun i => (Y ⊔ Z i).rel) (median a a b) (median a b b) :=
    generatedRel_median Y Z hz a b hy
  rwa [median_self_left, median_self_right] at h

/-- **Proposition 3.7 (coframe law)**: `Y ⊔ iInf Z = iInf (Y ⊔ Z ·)`.
Joins distribute over indexed meets in `S(X)`. -/
theorem sup_iInf (Y : SigmaSublocale α) (Z : ℕ → SigmaSublocale α) :
    Y ⊔ iInf Z = iInf (fun i => Y ⊔ Z i) :=
  le_antisymm (sup_iInf_le Y Z) (le_sup_iInf Y Z)

/-! ### Set-indexed coframe law

Generalizes `sup_iInf` from ℕ-indexed families to arbitrary sets.
Uses the same Jónsson median argument, adapted to `GeneratedRelSet`. -/

/-- Key lemma (Set-indexed): if the generated congruence from `S` relates `a` to `b`,
then for any congruence `Y` with `Y.rel x y`, the generated congruence from
`{(Y ⊔ Z).rel | Z ∈ S}` relates `median(x, a, y)` to `median(x, b, y)`.
Generalizes `generatedRel_median` from ℕ-indexed to Set-indexed. -/
theorem generatedRelSet_median
    (Y : SigmaSublocale α) (S : Set (SigmaSublocale α))
    {a b : α} (h : (SigmaSublocale.sInf S).rel a b) :
    ∀ x y, x ≡ y [σmod Y] →
      (SigmaSublocale.sInf (Set.image (Y ⊔ ·) S)).rel (median x a y) (median x b y) := by
  induction h with
  | @base r hr _ _ hab =>
    intro x y hxy
    obtain ⟨Z, hZ, rfl⟩ := Set.mem_setOf.mp hr
    exact GeneratedRelSet.base
      (Set.mem_setOf.mpr ⟨Y ⊔ Z, Set.mem_image_of_mem _ hZ, rfl⟩)
      ⟨Y.trans (congr_median_outer Y _ hxy) (Y.symm (congr_median_outer Y _ hxy)),
       congr_median_mid Z x y hab⟩
  | refl => intro _ _ _; exact GeneratedRelSet.refl _
  | symm _ ih => intro x y hxy; exact GeneratedRelSet.symm (ih x y hxy)
  | trans _ _ ih₁ ih₂ =>
    intro x y hxy; exact GeneratedRelSet.trans (ih₁ x y hxy) (ih₂ x y hxy)
  | inf_congr _ _ ih₁ ih₂ =>
    intro x y hxy
    rw [median_inf_mid, median_inf_mid]
    exact GeneratedRelSet.inf_congr (ih₁ x y hxy) (ih₂ x y hxy)
  | σSup_congr _ ih =>
    intro x y hxy
    rw [median_σSup_mid, median_σSup_mid]
    exact GeneratedRelSet.σSup_congr (fun i => ih i x y hxy)

/-- ≤ direction of the Set-indexed coframe law: `Y ⊔ sInf S ≤ sInf ((Y ⊔ ·) '' S)`. -/
theorem sup_sInf_le (Y : SigmaSublocale α) (S : Set (SigmaSublocale α)) :
    Y ⊔ InfSet.sInf S ≤ InfSet.sInf (Set.image (Y ⊔ ·) S) := by
  apply SigmaSublocale.le_sInf
  rintro _ ⟨Z, hZ, rfl⟩
  exact sup_le_sup_left (SigmaSublocale.sInf_le hZ) Y

/-- ≥ direction of the Set-indexed coframe law: `sInf ((Y ⊔ ·) '' S) ≤ Y ⊔ sInf S`. -/
theorem le_sup_sInf (Y : SigmaSublocale α) (S : Set (SigmaSublocale α)) :
    InfSet.sInf (Set.image (Y ⊔ ·) S) ≤ Y ⊔ InfSet.sInf S := by
  intro a b ⟨hy, hz⟩
  have h := generatedRelSet_median Y S hz a b hy
  rwa [median_self_left, median_self_right] at h

/-- **Set-indexed coframe law**: `Y ⊔ sInf S = sInf ((Y ⊔ ·) '' S)`.
Generalizes `sup_iInf` from ℕ-indexed meets to arbitrary meets. -/
theorem sup_sInf (Y : SigmaSublocale α) (S : Set (SigmaSublocale α)) :
    Y ⊔ InfSet.sInf S = InfSet.sInf (Set.image (Y ⊔ ·) S) :=
  le_antisymm (sup_sInf_le Y S) (le_sup_sInf Y S)

/-! ## Meet of open sublocale with any σ-congruence

The meet `openSub W ⊓ Y` has a concrete characterization: it relates `a` to `b`
iff `Y` relates `a ⊓ W` to `b ⊓ W`. No generated congruence is needed — the open
sublocale's simple structure (agreement on `W`-components) collapses the `GeneratedRel`.

This is the key lemma for Proposition 3.10 (distributivity of open sublocales). -/

/-- The relation `a ↦ b ↦ Y.rel (a ⊓ W) (b ⊓ W)` is a σ-congruence. -/
private def openInfCongr (W : α) (Y : SigmaSublocale α) : SigmaSublocale α where
  rel a b := Y.rel (a ⊓ W) (b ⊓ W)
  equiv := ⟨fun a => Y.refl (a ⊓ W),
            fun h => Y.symm h,
            fun h₁ h₂ => Y.trans h₁ h₂⟩
  inf_congr {a a' b b'} ha hb := by
    show Y.rel ((a ⊓ b) ⊓ W) ((a' ⊓ b') ⊓ W)
    -- Rewrite (x ⊓ y) ⊓ W = (x ⊓ W) ⊓ (y ⊓ W) using inf_inf_inf_comm + inf_idem
    have h₁ := inf_inf_inf_comm a W b W; rw [inf_idem] at h₁
    have h₂ := inf_inf_inf_comm a' W b' W; rw [inf_idem] at h₂
    rw [h₁.symm, h₂.symm]; exact Y.inf_congr ha hb
  σSup_congr {f g} h := by
    show Y.rel (SigmaCompleteLattice.σSup f ⊓ W) (SigmaCompleteLattice.σSup g ⊓ W)
    rw [SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq]
    exact Y.σSup_congr h

/-- `openInfCongr W Y ≤ openSub W`: if `a ⊓ W = b ⊓ W` then `Y.rel (a⊓W) (b⊓W)` by refl. -/
private theorem openInfCongr_le_openSub (W : α) (Y : SigmaSublocale α) :
    openInfCongr W Y ≤ openSub W :=
  fun a b (h : a ⊓ W = b ⊓ W) => show Y.rel (a ⊓ W) (b ⊓ W) from h ▸ Y.refl _

/-- `openInfCongr W Y ≤ Y`: from `Y.rel a b`, derive `Y.rel (a⊓W) (b⊓W)` by inf_congr. -/
private theorem openInfCongr_le (W : α) (Y : SigmaSublocale α) :
    openInfCongr W Y ≤ Y :=
  fun _ _ h => Y.inf_congr h (Y.refl W)

/-- **Characterization of `openSub W ⊓ Y`**: the meet of an open sublocale with
any σ-congruence relates `a` to `b` iff `Y` relates `a ⊓ W` to `b ⊓ W`.

→ direction: `openInfCongr W Y` is a σ-congruence ≤ both `openSub W` and `Y`,
hence ≤ their meet by `le_inf`.

← direction: chain `a ~_{openSub W} (a ⊓ W) ~_Y (b ⊓ W) ~_{openSub W} b`. -/
theorem openSub_inf_rel (W : α) (Y : SigmaSublocale α) (a b : α) :
    a ≡ b [σmod openSub W ⊓ Y] ↔ a ⊓ W ≡ b ⊓ W [σmod Y] := by
  constructor
  · exact le_inf (openInfCongr_le_openSub W Y) (openInfCongr_le W Y) a b
  · intro h
    have hW : ∀ c : α, (openSub W).rel c (c ⊓ W) :=
      fun c => show c ⊓ W = (c ⊓ W) ⊓ W by rw [inf_assoc, inf_idem]
    exact (openSub W ⊓ Y).trans
      ((openSub W ⊓ Y).trans
        (inf_le_left (a := openSub W) (b := Y) a (a ⊓ W) (hW a))
        (inf_le_right (a := openSub W) (b := Y) (a ⊓ W) (b ⊓ W) h))
      ((openSub W ⊓ Y).symm (inf_le_left (a := openSub W) (b := Y) b (b ⊓ W) (hW b)))

/-- Symmetric version of `openSub_inf_rel` for `Y ⊓ openSub W`. -/
theorem openSub_inf_rel' (W : α) (Y : SigmaSublocale α) (a b : α) :
    a ≡ b [σmod Y ⊓ openSub W] ↔ a ⊓ W ≡ b ⊓ W [σmod Y] := by
  rw [inf_comm]; exact openSub_inf_rel W Y a b

/-! ### Closed sublocale meet characterization -/

/-- The relation `a ↦ b ↦ Y.rel (a ⊔ W) (b ⊔ W)` is a σ-congruence. -/
private def closedInfCongr (W : α) (Y : SigmaSublocale α) : SigmaSublocale α where
  rel a b := Y.rel (a ⊔ W) (b ⊔ W)
  equiv := ⟨fun a => Y.refl (a ⊔ W),
            fun h => Y.symm h,
            fun h₁ h₂ => Y.trans h₁ h₂⟩
  inf_congr {a a' b b'} ha hb := by
    show Y.rel ((a ⊓ b) ⊔ W) ((a' ⊓ b') ⊔ W)
    rw [sup_inf_right, sup_inf_right]
    exact Y.inf_congr ha hb
  σSup_congr {f g} h := by
    show Y.rel (SigmaCompleteLattice.σSup f ⊔ W) (SigmaCompleteLattice.σSup g ⊔ W)
    rw [SigmaCompleteLattice.σSup_sup_eq, SigmaCompleteLattice.σSup_sup_eq]
    exact Y.σSup_congr h

private theorem closedInfCongr_le_closedSub (W : α) (Y : SigmaSublocale α) :
    closedInfCongr W Y ≤ closedSub W :=
  fun a b (h : a ⊔ W = b ⊔ W) => show Y.rel (a ⊔ W) (b ⊔ W) from h ▸ Y.refl _

private theorem closedInfCongr_le (W : α) (Y : SigmaSublocale α) :
    closedInfCongr W Y ≤ Y :=
  fun _ _ h => Y.sup_congr h (Y.refl W)

/-- **Characterization of `closedSub W ⊓ Y`**: the meet of a closed sublocale with
any σ-congruence relates `a` to `b` iff `Y` relates `a ⊔ W` to `b ⊔ W`. -/
theorem closedSub_inf_rel (W : α) (Y : SigmaSublocale α) (a b : α) :
    a ≡ b [σmod closedSub W ⊓ Y] ↔ a ⊔ W ≡ b ⊔ W [σmod Y] := by
  constructor
  · exact le_inf (closedInfCongr_le_closedSub W Y) (closedInfCongr_le W Y) a b
  · intro h
    have hW : ∀ c : α, (closedSub W).rel c (c ⊔ W) :=
      fun c => show c ⊔ W = (c ⊔ W) ⊔ W by rw [sup_assoc, sup_idem]
    exact (closedSub W ⊓ Y).trans
      ((closedSub W ⊓ Y).trans
        (inf_le_left (a := closedSub W) (b := Y) a (a ⊔ W) (hW a))
        (inf_le_right (a := closedSub W) (b := Y) (a ⊔ W) (b ⊔ W) h))
      ((closedSub W ⊓ Y).symm (inf_le_left (a := closedSub W) (b := Y) b (b ⊔ W) (hW b)))

/-- Symmetric version of `closedSub_inf_rel`. -/
theorem closedSub_inf_rel' (W : α) (Y : SigmaSublocale α) (a b : α) :
    a ≡ b [σmod Y ⊓ closedSub W] ↔ a ⊔ W ≡ b ⊔ W [σmod Y] := by
  rw [inf_comm]; exact closedSub_inf_rel W Y a b

/-! ## Proposition 3.10: Distributivity of open sublocales

Open sublocales distribute over indexed joins in both argument positions. -/

/-- **Prop 3.10.1**: `openSub W ⊓ iSup Y = iSup (fun i => openSub W ⊓ Y i)`.

Open sublocales distribute meets over indexed joins. Both sides reduce to
`∀ i, a ⊓ W ≡ b ⊓ W [σmod Y i]` via `openSub_inf_rel`. -/
theorem openSub_inf_iSup (W : α) (Y : ℕ → SigmaSublocale α) :
    openSub W ⊓ iSup Y = iSup (fun i => openSub W ⊓ Y i) := by
  ext a b; simp only [iSup_rel]; constructor
  · intro h i
    exact (openSub_inf_rel W (Y i) a b).mpr ((openSub_inf_rel W (iSup Y) a b).mp h i)
  · intro h
    exact (openSub_inf_rel W (iSup Y) a b).mpr
      (fun i => (openSub_inf_rel W (Y i) a b).mp (h i))

/-- **Prop 3.10.2**: `Y ⊓ openSub (σSup f) = iSup (fun i => Y ⊓ openSub (f i))`.

σ-sublocale meets distribute over countable open joins.
≤ direction: monotonicity. ≥ direction: `σSup_congr` + σ-distributivity. -/
theorem inf_openSub_σSup (Y : SigmaSublocale α) (f : ℕ → α) :
    Y ⊓ openSub (SigmaCompleteLattice.σSup f) = iSup (fun i => Y ⊓ openSub (f i)) := by
  ext a b; simp only [iSup_rel]; constructor
  · exact fun h i => inf_le_inf_left Y (openSub_mono (SigmaCompleteLattice.le_σSup f i)) a b h
  · intro h
    have h' : ∀ i, a ⊓ f i ≡ b ⊓ f i [σmod Y] :=
      fun i => (openSub_inf_rel' (f i) Y a b).mp (h i)
    rw [inf_comm]; exact (openSub_inf_rel _ Y a b).mpr
      (by rw [SigmaFrame.inf_σSup_eq, SigmaFrame.inf_σSup_eq]; exact Y.σSup_congr h')

/-! ## Open/closed sublocales preserve meets

`openSub` sends `⊓` in `O(X)` to `⊓` in `S(X)`, and `closedSub` sends `⊔` to `⊓`.
These follow immediately from `openSub_inf_rel` / `closedSub_inf_rel`. -/

/-- `openSub` preserves `⊓`: `openSub (W₁ ⊓ W₂) = openSub W₁ ⊓ openSub W₂`.

The congruence for `W₁ ⊓ W₂` is the *meet* (generated congruence / relational composition)
of the individual congruences, not their intersection. -/
theorem openSub_inf (W₁ W₂ : α) :
    openSub (W₁ ⊓ W₂) = openSub W₁ ⊓ openSub W₂ := by
  ext a b; rw [openSub_inf_rel]
  change _ ⊓ (W₁ ⊓ W₂) = _ ⊓ (W₁ ⊓ W₂) ↔ (_ ⊓ W₁) ⊓ W₂ = (_ ⊓ W₁) ⊓ W₂
  simp [inf_assoc]

/-- `closedSub` sends `⊔` to `⊓`: `closedSub (W₁ ⊔ W₂) = closedSub W₁ ⊓ closedSub W₂`. -/
theorem closedSub_sup (W₁ W₂ : α) :
    closedSub (W₁ ⊔ W₂) = closedSub W₁ ⊓ closedSub W₂ := by
  ext a b; rw [closedSub_inf_rel]
  change _ ⊔ (W₁ ⊔ W₂) = _ ⊔ (W₁ ⊔ W₂) ↔ (_ ⊔ W₁) ⊔ W₂ = (_ ⊔ W₁) ⊔ W₂
  simp [sup_assoc]

/-! ### Complementarity equalities -/

/-- **Prop 3.9.1**: `openSub W ⊔ closedSub W = ⊤`. -/
theorem openSub_sup_closedSub (W : α) : openSub W ⊔ closedSub W = ⊤ :=
  le_antisymm le_top (top_le_openSub_sup_closedSub W)

/-- **Prop 3.9.1**: `openSub W ⊓ closedSub W = ⊥`. -/
theorem openSub_inf_closedSub_eq_bot (W : α) : openSub W ⊓ closedSub W = ⊥ :=
  le_antisymm
    (fun a b _ => openSub_inf_closedSub W _ inf_le_left inf_le_right a b)
    bot_le

/-- When `W' ≤ W`, `openSub W ⊔ closedSub W' = ⊤`. -/
theorem openSub_sup_closedSub_of_le {W W' : α} (h : W' ≤ W) :
    openSub W ⊔ closedSub W' = ⊤ :=
  le_antisymm le_top
    (le_trans (top_le_openSub_sup_closedSub W) (sup_le_sup_left (closedSub_anti h) _))

/-! ## Coframe instance

`SigmaSublocale α` is a coframe: `⊔` distributes over `sInf`. This is the content of
Manuell's Corollary 2.52 (congruence lattice of a κ-frame is a frame, in inclusion
ordering), translated through the order reversal (our ordering is dual to inclusion).

The axiom `iInf_sup_le_sup_sInf` follows from `le_sup_sInf` (the hard direction
of the set-indexed coframe law, proved via the Jónsson median term). -/

instance : Order.Coframe (SigmaSublocale α) :=
  Order.Coframe.ofMinimalAxioms {
    __ := (inferInstance : CompleteLattice (SigmaSublocale α))
    iInf_sup_le_sup_sInf := fun Y S => by
      -- Goal: ⨅ Z ∈ S, Y ⊔ Z ≤ Y ⊔ sInf S
      -- This follows from le_sup_sInf : sInf ((Y ⊔ ·) '' S) ≤ Y ⊔ sInf S
      -- once we show ⨅ Z ∈ S, Y ⊔ Z ≤ sInf ((Y ⊔ ·) '' S).
      apply le_trans _ (le_sup_sInf Y S)
      apply SigmaSublocale.le_sInf
      rintro _ ⟨Z, hZ, rfl⟩
      exact biInf_le (fun z => Y ⊔ z) hZ
  }

end SigmaSublocale
