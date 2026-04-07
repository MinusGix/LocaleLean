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

## Main definitions

* `SigmaCongr` — a congruence on a σ-frame (presents a σ-sublocale)
* `SigmaCongr.openSub` — open σ-sublocale associated to an open
* `SigmaCongr.closedSub` — closed σ-sublocale associated to an open

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Definition 3.6
-/

universe u

/-- A σ-congruence on a σ-frame is an equivalence relation compatible with `⊓` and `σSup`.
This presents a σ-sublocale (Simpson, Definition 3.6). -/
structure SigmaCongr (α : Type u) [SigmaFrame α] where
  /-- The underlying relation. -/
  rel : α → α → Prop
  /-- The relation is an equivalence relation. -/
  equiv : Equivalence rel
  /-- Compatible with finite meets. -/
  inf_congr {a a' b b'} : rel a a' → rel b b' → rel (a ⊓ b) (a' ⊓ b')
  /-- Compatible with countable joins. -/
  σSup_congr {f g : ℕ → α} : (∀ i, rel (f i) (g i)) →
    rel (SigmaCompleteLattice.σSup f) (SigmaCompleteLattice.σSup g)

namespace SigmaCongr

variable {α : Type u} [SigmaFrame α]

theorem refl (Y : SigmaCongr α) (a : α) : Y.rel a a := Y.equiv.refl a
theorem symm (Y : SigmaCongr α) {a b : α} : Y.rel a b → Y.rel b a := Y.equiv.symm
theorem trans (Y : SigmaCongr α) {a b c : α} : Y.rel a b → Y.rel b c → Y.rel a c :=
  Y.equiv.trans

/-- The congruence as a `Setoid`. -/
def toSetoid (Y : SigmaCongr α) : Setoid α where
  r := Y.rel
  iseqv := Y.equiv

/-- Compatibility with `⊔` follows from `σSup` compatibility. -/
theorem sup_congr (Y : SigmaCongr α) {a a' b b'} (ha : Y.rel a a') (hb : Y.rel b b') :
    Y.rel (a ⊔ b) (a' ⊔ b') := by
  rw [SigmaCompleteLattice.sup_eq_σSup a b, SigmaCompleteLattice.sup_eq_σSup a' b']
  apply Y.σSup_congr; intro i
  match i with
  | 0 => exact ha
  | _ + 1 => exact hb

/-! ### Ordering -/

instance : LE (SigmaCongr α) where
  le Y Z := ∀ a b, Z.rel a b → Y.rel a b

instance : Preorder (SigmaCongr α) where
  le_refl _ _ _ h := h
  le_trans _ _ _ hYZ hZW a b hW := hYZ a b (hZW a b hW)

/-! ### Distinguished σ-sublocales -/

/-- The total σ-sublocale `X`. Its congruence is equality. Top element of `S(X)`. -/
def total : SigmaCongr α where
  rel := Eq
  equiv := eq_equivalence
  inf_congr h₁ h₂ := congrArg₂ (· ⊓ ·) h₁ h₂
  σSup_congr h := congrArg _ (funext h)

/-- The empty σ-sublocale. Its congruence identifies everything. Bottom of `S(X)`. -/
def empty : SigmaCongr α where
  rel _ _ := True
  equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  inf_congr _ _ := trivial
  σSup_congr _ := trivial

instance : Top (SigmaCongr α) where top := total
instance : Bot (SigmaCongr α) where bot := empty

theorem le_top (Y : SigmaCongr α) : Y ≤ ⊤ := fun _ _ h => h ▸ Y.refl _
theorem bot_le (Y : SigmaCongr α) : ⊥ ≤ Y := fun _ _ _ => trivial

/-! ### Open and closed σ-sublocales (Simpson, Definition 3.8) -/

/-- The *open σ-sublocale* associated to `W`. `U =_W V ⟺ U ⊓ W = V ⊓ W`. -/
def openSub (W : α) : SigmaCongr α where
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

/-- The *closed σ-sublocale* associated to `W`. `U =_{Wᶜ} V ⟺ U ⊔ W = V ⊔ W`. -/
def closedSub (W : α) : SigmaCongr α where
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

/-- The join (supremum) of two σ-congruences: both congruences must hold.
A larger congruence in our ordering means it refines more, so the join is the intersection. -/
instance : Max (SigmaCongr α) where
  max Y Z := {
    rel := fun a b => Y.rel a b ∧ Z.rel a b
    equiv := ⟨fun a => ⟨Y.refl a, Z.refl a⟩,
              fun ⟨h₁, h₂⟩ => ⟨Y.symm h₁, Z.symm h₂⟩,
              fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨Y.trans h₁ h₃, Z.trans h₂ h₄⟩⟩
    inf_congr := fun h₁ h₂ => ⟨Y.inf_congr h₁.1 h₂.1, Z.inf_congr h₁.2 h₂.2⟩
    σSup_congr := fun h => ⟨Y.σSup_congr (fun i => (h i).1), Z.σSup_congr (fun i => (h i).2)⟩
  }

@[simp] theorem sup_rel (Y Z : SigmaCongr α) (a b : α) :
    (Y ⊔ Z).rel a b ↔ Y.rel a b ∧ Z.rel a b := Iff.rfl

theorem le_sup_left' (Y Z : SigmaCongr α) : Y ≤ Y ⊔ Z := fun _ _ ⟨h, _⟩ => h
theorem le_sup_right' (Y Z : SigmaCongr α) : Z ≤ Y ⊔ Z := fun _ _ ⟨_, h⟩ => h
theorem sup_le' {Y Z W : SigmaCongr α} (hY : Y ≤ W) (hZ : Z ≤ W) : Y ⊔ Z ≤ W :=
  fun a b h => ⟨hY a b h, hZ a b h⟩

/-! ### Complementarity (Simpson, Proposition 3.9.1)

For any `W ∈ O(X)`, the open sublocale `W` and closed sublocale `Wᶜ` are complements:
- `openSub W ⊔ closedSub W = ⊤`: agreement on both parts implies equality
- The meet of `openSub W` and `closedSub W` refines `⊥`: automatic since `⊥` is trivial

The key mathematical content is the join direction. -/

/-- In a distributive lattice, if `U ⊓ W = V ⊓ W` and `U ⊔ W = V ⊔ W`, then `U = V`.

This is the lattice-theoretic content of complementarity. -/
theorem eq_of_inf_eq_sup_eq {α : Type u} [DistribLattice α] {U V W : α}
    (hinf : U ⊓ W = V ⊓ W) (hsup : U ⊔ W = V ⊔ W) : U = V := by
  -- U = U ⊓ (U ⊔ W) = U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W) = (U ⊓ V) ⊔ (V ⊓ W)
  --   = V ⊓ (U ⊔ W) = V ⊓ (V ⊔ W) = V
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

/-- `⊤ ≤ openSub W ⊔ closedSub W`: agreement on both parts implies equality.
(Simpson, Proposition 3.9.1 — the interesting direction of complementarity.)

Recall: `Y ≤ Z` means `∀ a b, Z.rel a b → Y.rel a b`.
So `⊤ ≤ Y` means `Y.rel a b → a = b`. -/
theorem top_le_openSub_sup_closedSub (W : α) : ⊤ ≤ openSub W ⊔ closedSub W := by
  intro a b hab
  -- hab : (openSub W ⊔ closedSub W).rel a b, i.e., a ⊓ W = b ⊓ W ∧ a ⊔ W = b ⊔ W
  exact eq_of_inf_eq_sup_eq hab.1 hab.2

/-- `openSub W ⊔ closedSub W ≤ ⊤`: equality implies agreement on both parts (trivial). -/
theorem openSub_sup_closedSub_le_top (W : α) : openSub W ⊔ closedSub W ≤ ⊤ := by
  intro a b (hab : a = b)
  exact ⟨congrArg (· ⊓ W) hab, congrArg (· ⊔ W) hab⟩

/-! ## Future work

- S(X) is a coframe (Prop 3.7): full lattice structure on `SigmaCongr`.
- General meet of σ-congruences (generated congruence).
- Antisymmetry for the partial order (may need propext or quotient).
- Embedding theorems: `openSub` preserves countable joins and finite meets (Prop 3.9.2).
- `closedSub` reverses order, maps ⊔ to meets and ⊓ to joins in S(X) (Prop 3.9.3).
- Distributivity of open sublocales over meets in S(X) (Prop 3.10).
-/

end SigmaCongr
