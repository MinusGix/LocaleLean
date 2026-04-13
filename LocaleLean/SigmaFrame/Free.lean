/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.DownSetSigma
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Free σ-frame on a set

Composing the free meet-semilattice-with-top adjunction (`G ↦ (Finset G)ᵒᵈ`) with
the free σ-frame on a meet-semilattice (`DownSetSigma`) yields the free σ-frame
on a set.

* `MeetGen G := (Finset G)ᵒᵈ` — free bounded meet-semilattice on `G` (meet = union,
  top = ∅; bottom doesn't exist in general, but isn't needed).
* `FreeσFrame G := DownSetSigma (MeetGen G)`.
* `unit : G → FreeσFrame G` — the universal generator.
* `FreeσFrame.lift : (G → M) → (FreeσFrame G →σ M)` — for any σ-frame `M`,
  the unique σ-frame homomorphism extending a function `f : G → M` along `unit`.
-/

universe u v

/-- Free bounded meet-semilattice on a set. As `Finset G` ordered by reverse
inclusion: meet = union, top = `∅`. -/
abbrev MeetGen (G : Type u) : Type u := (Finset G)ᵒᵈ

namespace MeetGen

variable {G : Type u} [DecidableEq G]

/-- The generator map `G → MeetGen G`, sending `g` to the singleton. -/
def gen (g : G) : MeetGen G := OrderDual.toDual ({g} : Finset G)

/-- Convert a `Finset G` into the corresponding element of `MeetGen G`. -/
def ofFinset (s : Finset G) : MeetGen G := OrderDual.toDual s

@[simp] theorem ofFinset_empty : ofFinset (∅ : Finset G) = ⊤ := rfl

@[simp] theorem ofFinset_union (s t : Finset G) :
    ofFinset (s ∪ t) = ofFinset s ⊓ ofFinset t := rfl

@[simp] theorem gen_eq (g : G) : gen g = ofFinset ({g} : Finset G) := rfl

end MeetGen

/-! ### Free σ-frame on a set -/

/-- The free σ-frame on a set `G`. -/
abbrev FreeσFrame (G : Type u) [DecidableEq G] : Type u := DownSetSigma (MeetGen G)

namespace FreeσFrame

variable {G : Type u} [DecidableEq G]

/-- The unit of the free-σ-frame adjunction. -/
def unit (g : G) : FreeσFrame G := DownSetSigma.principal (MeetGen.gen g)

/-- The σ-frame element corresponding to a finite subset of generators: their meet. -/
def ofFinset (s : Finset G) : FreeσFrame G := DownSetSigma.principal (MeetGen.ofFinset s)

@[simp] theorem ofFinset_empty : (ofFinset ∅ : FreeσFrame G) = ⊤ := by
  unfold ofFinset; rw [MeetGen.ofFinset_empty, DownSetSigma.principal_top]

@[simp] theorem ofFinset_singleton (g : G) : ofFinset ({g} : Finset G) = unit g := rfl

@[simp] theorem ofFinset_union (s t : Finset G) :
    (ofFinset (s ∪ t) : FreeσFrame G) = ofFinset s ⊓ ofFinset t := by
  unfold ofFinset
  rw [MeetGen.ofFinset_union, DownSetSigma.principal_inf]

@[simp] theorem unit_inf_unit (g g' : G) :
    (unit g ⊓ unit g' : FreeσFrame G) = ofFinset {g, g'} := by
  rw [show ({g, g'} : Finset G) = {g} ∪ {g'} from rfl, ofFinset_union]; rfl

/-! ### Lift / universal property

For any σ-frame `M` and any `f : G → M`, there is a unique σ-frame homomorphism
`FreeσFrame G →σ M` extending `f` along `unit`. The construction goes through the
free bounded meet-semilattice: `f` extends to `Finset.inf` on `MeetGen G`, then
to a σ-frame hom on `FreeσFrame G` via `DownSetSigma.liftHom`. -/

variable {M : Type v} [SigmaFrame M]

/-- The `⊓,⊤`-preserving map `MeetGen G → M` induced by `f : G → M`,
defined as `Finset.inf` of `f` over the underlying finset. -/
def finsetHom (f : G → M) : InfTopHom (MeetGen G) M where
  toFun s := (OrderDual.ofDual s).inf f
  map_inf' a b := by
    change (OrderDual.ofDual a ∪ OrderDual.ofDual b).inf f =
      (OrderDual.ofDual a).inf f ⊓ (OrderDual.ofDual b).inf f
    exact Finset.inf_union
  map_top' := by
    change (∅ : Finset G).inf f = ⊤
    exact Finset.inf_empty

@[simp] theorem finsetHom_apply (f : G → M) (s : MeetGen G) :
    finsetHom f s = (OrderDual.ofDual s).inf f := rfl

@[simp] theorem finsetHom_gen (f : G → M) (g : G) : finsetHom f (MeetGen.gen g) = f g := by
  change ({g} : Finset G).inf f = f g
  exact Finset.inf_singleton

/-- The σ-frame homomorphism `FreeσFrame G →σ M` induced by `f : G → M`. -/
noncomputable def lift (f : G → M) : FreeσFrame G →σ M :=
  DownSetSigma.liftHom (finsetHom f)

@[simp] theorem lift_unit (f : G → M) (g : G) : lift f (unit g) = f g := by
  unfold lift unit
  rw [DownSetSigma.liftHom_principal, finsetHom_gen]

/-- Uniqueness: any σ-frame hom from `FreeσFrame G` agreeing with `f` on
generators equals `lift f`. -/
theorem lift_unique (f : G → M) (φ : FreeσFrame G →σ M)
    (h : ∀ g, φ (unit g) = f g) : φ = lift f := by
  apply DownSetSigma.liftHom_unique (finsetHom f) φ
  intro s
  -- Reduce to a statement about Finset, then induct
  suffices ∀ t : Finset G,
      φ (DownSetSigma.principal (MeetGen.ofFinset t)) = (finsetHom f) (MeetGen.ofFinset t)
    from this (OrderDual.ofDual s)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [show MeetGen.ofFinset (∅ : Finset G) = ⊤ from rfl,
        DownSetSigma.principal_top, map_top]
    change (⊤ : M) = (∅ : Finset G).inf f
    exact Finset.inf_empty.symm
  | insert g₀ t' _ ih =>
    have hsplit : MeetGen.ofFinset (insert g₀ t') =
        MeetGen.gen g₀ ⊓ MeetGen.ofFinset t' := by
      change MeetGen.ofFinset (insert g₀ t') = MeetGen.ofFinset ({g₀} ∪ t')
      rw [Finset.insert_eq]
    rw [hsplit, DownSetSigma.principal_inf, map_inf, ih,
        show DownSetSigma.principal (MeetGen.gen g₀) = unit g₀ from rfl, h]
    change f g₀ ⊓ t'.inf f = (insert g₀ t').inf f
    rw [Finset.inf_insert]

/-! ### Functoriality

`FreeσFrame` is a functor from `Set ↪ DecidableEq` to σ-frames: a function
`G → H` lifts to a σ-frame homomorphism `FreeσFrame G →σ FreeσFrame H`. -/

variable {H : Type*} [DecidableEq H]

/-- The σ-frame hom induced on free σ-frames by a function on generators. -/
noncomputable def map (f : G → H) : FreeσFrame G →σ FreeσFrame H :=
  lift (fun g => unit (f g))

@[simp] theorem map_unit (f : G → H) (g : G) : map f (unit g) = unit (f g) :=
  lift_unit _ g

theorem map_id : map (id : G → G) = SigmaFrameHom.id := by
  symm
  apply lift_unique
  intro g; rfl

theorem map_comp {K : Type*} [DecidableEq K] (g : H → K) (f : G → H) :
    map (g ∘ f) = (map g).comp (map f) := by
  symm
  apply lift_unique
  intro a
  change map g (map f (unit a)) = unit (g (f a))
  rw [map_unit, map_unit]

end FreeσFrame
