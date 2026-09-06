/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Point
import LocaleLean.SigmaIdealFrame

/-!
# Manuell §1.4 — κ-spaces and the Σ ⊣ Ω adjunction

A *κ-space* (Manuell Def 4.1; for κ = ω₁, *σ-space*) is a pair `(X, τ)` where
`X` is a set and `τ ⊆ 2^X` is a sub-σ-frame of the powerset (closed under
finite intersection and countable union, containing `∅` and `X`).

Manuell sets up a contravariant adjunction `Σ ⊣ Ω`:

* `Ω(X, τ) := τ` (the σ-frame of κ-opens).
* `ΣL := (Hom(L, 𝟚), {U_a | a ∈ L})` with `U_a := {f | f a = ⊤}`.

We build the minimal infrastructure needed for `σ_L : L →σ ΩΣL` (the unit of
the adjunction), which is the missing piece for Manuell Thm 4.15.

## Main definitions

* `KSpace` — bundled κ-space.
* `KSpace.Opens X` — the κ-opens, a σ-frame.
* `Sigma` — Manuell's Σ functor; produces a κ-space from a σ-frame whose
  carrier is `Point α` and whose opens are `{U_a | a : α}`.
* `Sigma.basicOpen a` — the κ-open `U_a := {f : Point α | f a}`.
* `unitHom : α →σ KSpace.Opens (Sigma α)` — the unit `σ_L` of `Σ ⊣ Ω`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.4 (κ-spaces aside).
-/

universe u

/-- A κ-space (here, σ-space): a set `X` plus a sub-σ-frame `opens ⊆ 2^X`. -/
structure KSpace where
  carrier : Type u
  opens : Set (Set carrier)
  empty_mem : ∅ ∈ opens
  univ_mem : Set.univ ∈ opens
  inter_mem : ∀ ⦃U V⦄, U ∈ opens → V ∈ opens → U ∩ V ∈ opens
  iUnion_mem : ∀ ⦃f : ℕ → Set carrier⦄, (∀ n, f n ∈ opens) → (⋃ n, f n) ∈ opens

namespace KSpace

variable (X : KSpace.{u})

instance : CoeSort KSpace (Type u) := ⟨KSpace.carrier⟩

/-- The κ-opens of `X` as a σ-frame, viewed via `Set X` with the order
inherited from `Set.instOrder`. -/
def Opens : Type u := X.opens

namespace Opens

instance : SetLike X.Opens X.carrier where
  coe U := U.1
  coe_injective U V h := Subtype.ext h

/-- Countable union of κ-opens, indexed by ℕ. -/
def σSup (f : ℕ → X.Opens) : X.Opens :=
  ⟨⋃ n, (f n : Set X.carrier), X.iUnion_mem (fun n => (f n).2)⟩

/-- Binary union of two κ-opens, expressed via `σSup`. -/
def sup (U V : X.Opens) : X.Opens :=
  σSup X (fun n => match n with | 0 => U | _ + 1 => V)

/-- Binary intersection of two κ-opens. -/
def inf (U V : X.Opens) : X.Opens :=
  ⟨(U : Set X.carrier) ∩ V, X.inter_mem U.2 V.2⟩

instance : LE X.Opens := ⟨fun U V => (U : Set X.carrier) ⊆ V⟩

theorem le_def {U V : X.Opens} : U ≤ V ↔ (U : Set X.carrier) ⊆ V := Iff.rfl

instance : PartialOrder X.Opens where
  le_refl _ := Set.Subset.refl _
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)

instance : Lattice X.Opens where
  sup := sup X
  inf := inf X
  inf_le_left U V := Set.inter_subset_left (s := (U : Set X.carrier))
  inf_le_right U V := Set.inter_subset_right (s := (U : Set X.carrier))
  le_inf _ _ _ := Set.subset_inter
  le_sup_left U V := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  le_sup_right U V := fun x hx => Set.mem_iUnion.mpr ⟨1, hx⟩
  sup_le U V W hU hV := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    cases n with
    | zero => exact hU hn
    | succ _ => exact hV hn

@[simp] theorem coe_inf (U V : X.Opens) :
    ((U ⊓ V : X.Opens) : Set X.carrier) = (U : Set X.carrier) ∩ V := rfl
@[simp] theorem coe_σSup (f : ℕ → X.Opens) :
    ((σSup X f : X.Opens) : Set X.carrier) = ⋃ n, (f n : Set X.carrier) := rfl

instance : BoundedOrder X.Opens where
  top := ⟨Set.univ, X.univ_mem⟩
  bot := ⟨∅, X.empty_mem⟩
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim

@[simp] theorem coe_top : ((⊤ : X.Opens) : Set X.carrier) = Set.univ := rfl
@[simp] theorem coe_bot : ((⊥ : X.Opens) : Set X.carrier) = ∅ := rfl

noncomputable instance : SigmaCompleteLattice X.Opens where
  σSup := σSup X
  le_σSup f i := fun x hx => Set.mem_iUnion.mpr ⟨i, hx⟩
  σSup_le f U h := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact h n hn

noncomputable instance : SigmaFrame X.Opens where
  inf_σSup_le U f := by
    intro x hx
    rcases hx with ⟨hU, hSup⟩
    rcases Set.mem_iUnion.mp hSup with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hU, hn⟩

end Opens

end KSpace

/-! ### The Σ functor: σ-frame → κ-space -/

namespace Sigma

variable (α : Type u) [SigmaFrame α]

/-- The basic κ-open `U_a := {f : Point α | f a}` for `a : α`. -/
def basicOpen (a : α) : Set (Point α) := {f | f a}

@[simp] theorem mem_basicOpen {a : α} {f : Point α} :
    f ∈ basicOpen α a ↔ f a := Iff.rfl

/-- `U_⊥ = ∅`. -/
@[simp] theorem basicOpen_bot : basicOpen α (⊥ : α) = ∅ := by
  ext f
  simp only [mem_basicOpen, Set.mem_empty_iff_false, iff_false]
  intro h
  rw [f.map_bot] at h
  exact h

/-- `U_⊤ = univ`. -/
@[simp] theorem basicOpen_top : basicOpen α (⊤ : α) = Set.univ := by
  ext f
  simp only [mem_basicOpen, Set.mem_univ, iff_true]
  rw [f.map_top]
  trivial

/-- `U_{a ⊓ b} = U_a ∩ U_b`. -/
@[simp] theorem basicOpen_inf (a b : α) :
    basicOpen α (a ⊓ b) = basicOpen α a ∩ basicOpen α b := by
  ext f
  simp only [mem_basicOpen, Set.mem_inter_iff]
  rw [f.map_inf]
  exact ⟨id, id⟩

/-- `U_{σSup f} = ⋃ n, U_{f n}`. -/
@[simp] theorem basicOpen_σSup (f : ℕ → α) :
    basicOpen α (SigmaCompleteLattice.σSup f) = ⋃ n, basicOpen α (f n) := by
  ext g
  simp only [mem_basicOpen, Set.mem_iUnion]
  rw [g.map_σSup]
  exact Point.σSup_prop_iff _

end Sigma

/-- The κ-space `ΣL` (Manuell's spatial functor): points are σ-frame homs
`L →σ Prop`, κ-opens are the basic ones `U_a` and their closures under finite
intersection and countable union. -/
noncomputable def Sigma.toKSpace (α : Type u) [SigmaFrame α] : KSpace where
  carrier := Point α
  opens := Set.range (Sigma.basicOpen α)
  empty_mem := ⟨⊥, Sigma.basicOpen_bot α⟩
  univ_mem := ⟨⊤, Sigma.basicOpen_top α⟩
  inter_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ⊓ b, Sigma.basicOpen_inf α a b⟩
  iUnion_mem := by
    rintro f hf
    choose g hg using hf
    refine ⟨SigmaCompleteLattice.σSup g, ?_⟩
    rw [Sigma.basicOpen_σSup]
    congr 1
    funext n
    exact hg n

/-! ### Unit `σ_L : L →σ ΩΣL` -/

namespace Sigma

variable {α : Type u} [SigmaFrame α]

/-- The κ-open `U_a` packaged as an element of `Opens (Sigma.toKSpace α)`. -/
noncomputable def basicOpenInOpens (a : α) :
    KSpace.Opens (Sigma.toKSpace α) :=
  ⟨basicOpen α a, ⟨a, rfl⟩⟩

theorem coe_basicOpenInOpens (a : α) :
    ((basicOpenInOpens (α := α) a).1 : Set (Point α)) = basicOpen α a := rfl

/-- **Unit `σ_L : L →σ ΩΣL`** of the Σ ⊣ Ω adjunction. -/
noncomputable def unitHom : α →σ KSpace.Opens (Sigma.toKSpace α) where
  toFun := basicOpenInOpens
  map_inf' a b := SetLike.coe_injective (basicOpen_inf α a b)
  map_top' := SetLike.coe_injective (basicOpen_top α)
  map_bot' := SetLike.coe_injective (basicOpen_bot α)
  map_σSup' f := SetLike.coe_injective (by
    show (basicOpenInOpens (SigmaCompleteLattice.σSup f)).1 = _
    rw [coe_basicOpenInOpens, basicOpen_σSup]
    rfl)

theorem unitHom_apply (a : α) : (unitHom a : (Sigma.toKSpace α).Opens) =
    basicOpenInOpens a := rfl

end Sigma

/-! ### Continuous κ-maps and functoriality of Σ, Ω

A *continuous κ-map* `f : X → Y` between κ-spaces is a function on underlying
sets whose preimage sends κ-opens of `Y` to κ-opens of `X`. This makes `Ω` a
contravariant functor `KSpace → SigmaFrame` on the morphism level, and lets us
define `Σ` on morphisms by precomposition.

Manuell uses these maps to state the counit `ε_X : X → ΣΩX` (sobrification)
and the full Σ ⊣ Ω hom-set bijection.
-/

/-- A continuous map of κ-spaces: a function whose preimage preserves κ-opens. -/
structure KSpaceMap (X Y : KSpace.{u}) where
  /-- The underlying function on points. -/
  toFun : X.carrier → Y.carrier
  /-- Preimage of a κ-open is a κ-open. -/
  preimage_mem : ∀ ⦃V : Set Y.carrier⦄, V ∈ Y.opens → toFun ⁻¹' V ∈ X.opens

namespace KSpaceMap

variable {X Y Z : KSpace.{u}}

instance : FunLike (KSpaceMap X Y) X.carrier Y.carrier where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr

@[ext] theorem ext {f g : KSpaceMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Identity κ-map. -/
def id (X : KSpace.{u}) : KSpaceMap X X where
  toFun := _root_.id
  preimage_mem _ hV := by simpa using hV

@[simp] theorem id_apply (x : X.carrier) : (id X) x = x := rfl

/-- Composition of κ-maps. -/
def comp (g : KSpaceMap Y Z) (f : KSpaceMap X Y) : KSpaceMap X Z where
  toFun := g.toFun ∘ f.toFun
  preimage_mem _ hV := f.preimage_mem (g.preimage_mem hV)

@[simp] theorem comp_apply (g : KSpaceMap Y Z) (f : KSpaceMap X Y) (x : X.carrier) :
    (g.comp f) x = g (f x) := rfl

/-- **Ω on morphisms**: preimage as a σ-frame hom `ΩY →σ ΩX`. -/
noncomputable def Omega (f : KSpaceMap X Y) : Y.Opens →σ X.Opens where
  toFun V := ⟨f ⁻¹' (V : Set Y.carrier), f.preimage_mem V.2⟩
  map_inf' U V := SetLike.coe_injective (by
    show f ⁻¹' ((U : Set Y.carrier) ∩ V) = f ⁻¹' (U : Set Y.carrier) ∩ f ⁻¹' V
    rfl)
  map_top' := SetLike.coe_injective (by
    show f ⁻¹' Set.univ = Set.univ
    rfl)
  map_bot' := SetLike.coe_injective (by
    show f ⁻¹' ∅ = ∅
    rfl)
  map_σSup' g := SetLike.coe_injective (by
    show f ⁻¹' (⋃ n, (g n : Set Y.carrier)) = ⋃ n, f ⁻¹' (g n : Set Y.carrier)
    exact Set.preimage_iUnion)

@[simp] theorem Omega_coe (f : KSpaceMap X Y) (V : Y.Opens) :
    ((Omega f V : X.Opens) : Set X.carrier) = f ⁻¹' (V : Set Y.carrier) := rfl

theorem Omega_id (X : KSpace) : Omega (id X) = SigmaFrameHom.id := by
  ext V; rfl

theorem Omega_comp (g : KSpaceMap Y Z) (f : KSpaceMap X Y) :
    Omega (g.comp f) = (Omega f).comp (Omega g) := by
  ext V; rfl

end KSpaceMap

/-! ### Σ on morphisms -/

namespace Sigma

variable {α β : Type u} [SigmaFrame α] [SigmaFrame β]

/-- **Σ on morphisms**: a σ-frame hom `h : α →σ β` yields a continuous κ-map
`Σh : Σβ → Σα` by precomposition of points. -/
noncomputable def sigmaMap (h : α →σ β) :
    KSpaceMap (Sigma.toKSpace β) (Sigma.toKSpace α) where
  toFun (f : Point β) := f.comp h
  preimage_mem := by
    rintro _ ⟨a, rfl⟩
    refine ⟨h a, ?_⟩
    ext (f : Point β)
    change f (h a) ↔ (f.comp h) a
    rfl

theorem sigmaMap_apply (h : α →σ β) (f : Point β) :
    (sigmaMap h) f = f.comp h := rfl

end Sigma

/-! ### Counit `ε_X : X → ΣΩX` (sobrification unit) -/

namespace KSpace

variable (X : KSpace.{u})

/-- For a point `x : X`, the map `V ↦ (x ∈ V)` is a σ-frame hom `ΩX →σ Prop`,
i.e., a `Point ΩX`. -/
noncomputable def pointAt (x : X.carrier) : Point X.Opens where
  toFun V := x ∈ (V : Set X.carrier)
  map_inf' U V := propext (by
    show x ∈ ((U ⊓ V : X.Opens) : Set X.carrier) ↔ _
    rw [Opens.coe_inf]; rfl)
  map_top' := propext (by
    show x ∈ ((⊤ : X.Opens) : Set X.carrier) ↔ True
    rw [Opens.coe_top]; exact ⟨fun _ => trivial, fun _ => trivial⟩)
  map_bot' := propext (by
    show x ∈ ((⊥ : X.Opens) : Set X.carrier) ↔ False
    rw [Opens.coe_bot]; exact ⟨fun h => h, fun h => h.elim⟩)
  map_σSup' f := propext (by
    change x ∈ ((SigmaCompleteLattice.σSup f : X.Opens) : Set X.carrier) ↔ _
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact (Point.σSup_prop_iff _).mpr ⟨n, hx⟩
    · intro h
      obtain ⟨n, hn⟩ := (Point.σSup_prop_iff _).mp h
      exact ⟨_, ⟨n, rfl⟩, hn⟩)

@[simp] theorem pointAt_apply (x : X.carrier) (V : X.Opens) :
    pointAt X x V ↔ x ∈ (V : Set X.carrier) := Iff.rfl

/-- **Counit `ε_X : X → ΣΩX`** of the Σ ⊣ Ω adjunction: sends a point of `X`
to the σ-frame hom `ΩX →σ Prop` of membership. -/
noncomputable def counit : KSpaceMap X (Sigma.toKSpace X.Opens) where
  toFun := pointAt X
  preimage_mem := by
    rintro _ ⟨V, rfl⟩
    change (V : Set X.carrier) ∈ X.opens
    exact V.2

@[simp] theorem counit_apply (x : X.carrier) : counit X x = pointAt X x := rfl

end KSpace
