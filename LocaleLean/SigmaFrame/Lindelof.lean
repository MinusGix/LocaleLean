/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Regular
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-!
# Manuell §1.6 — Compact, Lindelöf, Noetherian frames

A frame `α` (here, an `Order.Frame`) and an element `a : α` admit κ-cover
properties:

* `IsCompactElem a`: every `S ⊆ α` with `a ≤ sSup S` has a finite subset
  `T ⊆ S` with `a ≤ sSup T`.
* `IsLindelofElem a`: same with countable `T`. (For us this is "κ-Lindelöf"
  with κ = ℵ₁; the Manuell `κ`-Lindelöf is parameterized.)
* `IsCompact α := IsCompactElem (⊤ : α)`.
* `IsLindelof α := IsLindelofElem (⊤ : α)`.
* `IsNoetherian α`: every element is compact.

Manuell observes that complemented elements of a κ-Lindelöf frame are
themselves κ-Lindelöf elements (`IsCompactElem.of_isCompl_of_isLindelof` and
the Lindelöf analogue).

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.6.
-/

universe u

variable {α : Type u}

namespace Frame

/-! ### Compact / Lindelöf elements -/

/-- An element `a` of a frame is *compact* if every cover has a finite subcover. -/
def IsCompactElem [Order.Frame α] (a : α) : Prop :=
  ∀ S : Set α, a ≤ sSup S → ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ a ≤ sSup T

/-- An element `a` of a frame is *Lindelöf* (κ = ℵ₁ case of Manuell's
κ-Lindelöf) if every cover has a countable subcover. -/
def IsLindelofElem [Order.Frame α] (a : α) : Prop :=
  ∀ S : Set α, a ≤ sSup S → ∃ T : Set α, T ⊆ S ∧ T.Countable ∧ a ≤ sSup T

theorem IsCompactElem.isLindelof [Order.Frame α] {a : α}
    (h : IsCompactElem a) : IsLindelofElem a := fun S hS => by
  obtain ⟨T, hTS, hTfin, hT⟩ := h S hS
  exact ⟨T, hTS, hTfin.countable, hT⟩

/-! ### Frame-level conditions -/

/-- A frame is *compact* if its top element is compact. -/
def IsCompact (α : Type u) [Order.Frame α] : Prop := IsCompactElem (⊤ : α)

/-- A frame is *Lindelöf* if its top element is Lindelöf. -/
def IsLindelof (α : Type u) [Order.Frame α] : Prop := IsLindelofElem (⊤ : α)

/-- A frame is *Noetherian* if every element is compact. -/
def IsNoetherian (α : Type u) [Order.Frame α] : Prop := ∀ a : α, IsCompactElem a

theorem IsCompact.toIsLindelof [Order.Frame α] (h : IsCompact α) :
    IsLindelof α :=
  IsCompactElem.isLindelof (a := (⊤ : α)) h

theorem IsNoetherian.isCompact [Order.Frame α] (h : IsNoetherian α) :
    IsCompact α := h ⊤

/-! ### Complemented elements inherit the cover property -/

/-- A complemented element of a Lindelöf frame is itself a Lindelöf element. -/
theorem IsLindelofElem.of_isCompl_of_isLindelof [Order.Frame α] {a b : α}
    (hcompl : IsCompl a b) (hTop : IsLindelof α) : IsLindelofElem a := by
  intro S hS
  -- Add `b` to the family: `⊤ = a ⊔ b ≤ b ⊔ sSup S = sSup (insert b S)`.
  have hcover : (⊤ : α) ≤ sSup (insert b S) := by
    rw [← hcompl.sup_eq_top]
    refine sup_le ?_ ?_
    · exact hS.trans (sSup_le_sSup (Set.subset_insert _ _))
    · exact le_sSup (Set.mem_insert _ _)
  obtain ⟨T, hTsub, hTcount, hT⟩ := hTop _ hcover
  -- Restrict `T` to `S`.
  refine ⟨T ∩ S, Set.inter_subset_right, hTcount.mono Set.inter_subset_left, ?_⟩
  -- `a = a ⊓ ⊤ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) = a ⊓ sSup (T ∩ S)`.
  have hT' : (⊤ : α) ≤ b ⊔ sSup (T ∩ S) := by
    refine hT.trans ?_
    -- `sSup T ≤ b ⊔ sSup (T ∩ S)`: split `T = (T ∩ {b}) ∪ (T ∩ S)`-style argument.
    refine sSup_le (fun x hxT => ?_)
    rcases hTsub hxT with rfl | hxS
    · exact le_sup_left
    · exact le_sup_of_le_right (le_sSup ⟨hxT, hxS⟩)
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) := inf_le_inf_left a hT'
    _ = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) := inf_sup_left a b _
    _ = ⊥ ⊔ (a ⊓ sSup (T ∩ S)) := by rw [hcompl.inf_eq_bot]
    _ = a ⊓ sSup (T ∩ S) := bot_sup_eq _
    _ ≤ sSup (T ∩ S) := inf_le_right

/-- A complemented element of a compact frame is itself a compact element. -/
theorem IsCompactElem.of_isCompl_of_isCompact [Order.Frame α] {a b : α}
    (hcompl : IsCompl a b) (hTop : IsCompact α) : IsCompactElem a := by
  intro S hS
  have hcover : (⊤ : α) ≤ sSup (insert b S) := by
    rw [← hcompl.sup_eq_top]
    refine sup_le ?_ ?_
    · exact hS.trans (sSup_le_sSup (Set.subset_insert _ _))
    · exact le_sSup (Set.mem_insert _ _)
  obtain ⟨T, hTsub, hTfin, hT⟩ := hTop _ hcover
  refine ⟨T ∩ S, Set.inter_subset_right, hTfin.subset Set.inter_subset_left, ?_⟩
  have hT' : (⊤ : α) ≤ b ⊔ sSup (T ∩ S) := by
    refine hT.trans ?_
    refine sSup_le (fun x hxT => ?_)
    rcases hTsub hxT with rfl | hxS
    · exact le_sup_left
    · exact le_sup_of_le_right (le_sSup ⟨hxT, hxS⟩)
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) := inf_le_inf_left a hT'
    _ = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) := inf_sup_left a b _
    _ = ⊥ ⊔ (a ⊓ sSup (T ∩ S)) := by rw [hcompl.inf_eq_bot]
    _ = a ⊓ sSup (T ∩ S) := bot_sup_eq _
    _ ≤ sSup (T ∩ S) := inf_le_right

/-! ### Closure under joins -/

/-- A countable join of Lindelöf elements is Lindelöf. -/
theorem IsLindelofElem.σSup [Order.Frame α] (f : ℕ → α)
    (h : ∀ n, IsLindelofElem (f n)) : IsLindelofElem (⨆ n, f n) := by
  intro S hS
  -- For each n, pick a countable cover `T n ⊆ S` of `f n`.
  choose T hTsub hTcnt hTcov using
    (fun n => h n S (le_trans (le_iSup f n) hS))
  refine ⟨⋃ n, T n, Set.iUnion_subset hTsub,
         Set.countable_iUnion hTcnt, ?_⟩
  refine iSup_le (fun n => (hTcov n).trans ?_)
  exact sSup_le_sSup (Set.subset_iUnion T n)

/-- Binary join of compact elements is compact. -/
theorem IsCompactElem.sup [Order.Frame α] {a b : α}
    (ha : IsCompactElem a) (hb : IsCompactElem b) : IsCompactElem (a ⊔ b) := by
  intro S hS
  obtain ⟨Ta, hTaS, hTaF, hTa⟩ := ha S (le_sup_left.trans hS)
  obtain ⟨Tb, hTbS, hTbF, hTb⟩ := hb S (le_sup_right.trans hS)
  refine ⟨Ta ∪ Tb, Set.union_subset hTaS hTbS, hTaF.union hTbF, ?_⟩
  refine sup_le ?_ ?_
  · exact hTa.trans (sSup_le_sSup Set.subset_union_left)
  · exact hTb.trans (sSup_le_sSup Set.subset_union_right)

/-- Binary join of Lindelöf elements is Lindelöf. -/
theorem IsLindelofElem.sup [Order.Frame α] {a b : α}
    (ha : IsLindelofElem a) (hb : IsLindelofElem b) : IsLindelofElem (a ⊔ b) := by
  intro S hS
  obtain ⟨Ta, hTaS, hTaC, hTa⟩ := ha S (le_sup_left.trans hS)
  obtain ⟨Tb, hTbS, hTbC, hTb⟩ := hb S (le_sup_right.trans hS)
  refine ⟨Ta ∪ Tb, Set.union_subset hTaS hTbS, hTaC.union hTbC, ?_⟩
  refine sup_le ?_ ?_
  · exact hTa.trans (sSup_le_sSup Set.subset_union_left)
  · exact hTb.trans (sSup_le_sSup Set.subset_union_right)

/-! ### Transport along order isomorphisms -/

/-- `IsLindelofElem` transports along a frame order isomorphism. -/
theorem IsLindelofElem.orderIso {β : Type*} [Order.Frame α] [Order.Frame β]
    (e : α ≃o β) {a : α} (h : IsLindelofElem a) : IsLindelofElem (e a) := by
  intro S hS
  have h' : a ≤ sSup (e.symm '' S) := by
    rw [sSup_image, ← e.symm.map_sSup]
    have : e.symm (e a) ≤ e.symm (sSup S) := e.symm.monotone hS
    rwa [e.symm_apply_apply] at this
  obtain ⟨T, hTsub, hTcnt, hTcov⟩ := h _ h'
  refine ⟨e '' T, ?_, hTcnt.image _, ?_⟩
  · rintro _ ⟨x, hxT, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hTsub hxT
    rw [← hy, e.apply_symm_apply]; exact hyS
  · rw [sSup_image, ← e.map_sSup]
    exact e.monotone hTcov

/-- `IsCompactElem` transports along a frame order isomorphism. -/
theorem IsCompactElem.orderIso {β : Type*} [Order.Frame α] [Order.Frame β]
    (e : α ≃o β) {a : α} (h : IsCompactElem a) : IsCompactElem (e a) := by
  intro S hS
  have h' : a ≤ sSup (e.symm '' S) := by
    rw [sSup_image, ← e.symm.map_sSup]
    have : e.symm (e a) ≤ e.symm (sSup S) := e.symm.monotone hS
    rwa [e.symm_apply_apply] at this
  obtain ⟨T, hTsub, hTfin, hTcov⟩ := h _ h'
  refine ⟨e '' T, ?_, hTfin.image _, ?_⟩
  · rintro _ ⟨x, hxT, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hTsub hxT
    rw [← hy, e.apply_symm_apply]; exact hyS
  · rw [sSup_image, ← e.map_sSup]
    exact e.monotone hTcov

/-- `IsLindelof` transports along a frame order isomorphism. -/
theorem IsLindelof.orderIso {β : Type*} [Order.Frame α] [Order.Frame β]
    (e : α ≃o β) (h : IsLindelof α) : IsLindelof β := by
  intro S hS
  have h' : (⊤ : α) ≤ sSup (e.symm '' S) := by
    rw [← e.symm.map_top, sSup_image, ← e.symm.map_sSup]
    exact e.symm.monotone hS
  obtain ⟨T, hTsub, hTcnt, hTcov⟩ := h _ h'
  refine ⟨e '' T, ?_, hTcnt.image _, ?_⟩
  · rintro _ ⟨x, hxT, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hTsub hxT
    rw [← hy, e.apply_symm_apply]
    exact hyS
  · rw [← e.map_top, sSup_image, ← e.map_sSup]
    exact e.monotone hTcov

end Frame

/-! ### Subframe inheritance

If `α` is a subframe of `β` (via an injective frame hom), then any element of
`α` whose image in `β` is Lindelöf/compact is itself Lindelöf/compact in `α`. -/

namespace Frame

/-- A frame hom that is injective is order-reflecting. -/
private theorem FrameHom_le_iff_of_injective {β : Type*} [Order.Frame α] [Order.Frame β]
    (f : FrameHom α β) (hf : Function.Injective f) {a b : α} : f a ≤ f b ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono f h⟩
  have : f (a ⊓ b) = f a := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (hf this)

/-- Subframe inheritance for Lindelöf: an element whose image under an
injective frame hom is Lindelöf in the codomain is itself Lindelöf. -/
theorem IsLindelofElem.of_frameHom_injective {β : Type*} [Order.Frame α] [Order.Frame β]
    (f : FrameHom α β) (hf : Function.Injective f) {a : α}
    (h : IsLindelofElem (f a)) : IsLindelofElem a := by
  intro S hS
  have hfS : f a ≤ sSup (f '' S) := by
    rw [← FrameHomClass.map_sSup]; exact OrderHomClass.mono f hS
  obtain ⟨T', hT'sub, hT'cnt, hT'cov⟩ := h _ hfS
  let T : Set α := {x ∈ S | f x ∈ T'}
  have hTsub : T ⊆ S := fun _ hx => hx.1
  have hf_image : f '' T = T' := by
    ext t
    refine ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx.2, fun ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hT'sub ht
    exact ⟨x, ⟨hx, ht⟩, rfl⟩
  refine ⟨T, hTsub, ?_, ?_⟩
  · -- T is countable: f restricted to T is injective, image is T' countable.
    exact (hT'cnt.preimage hf).mono (fun x hx => hx.2)
  · -- a ≤ sSup T: lift via injectivity + f preserves sSup.
    rw [← (FrameHom_le_iff_of_injective f hf)]
    calc f a ≤ sSup T' := hT'cov
      _ = sSup (f '' T) := by rw [hf_image]
      _ = f (sSup T) := (FrameHomClass.map_sSup f T).symm

end Frame

/-! ### Strong inclusions (Manuell §1.6)

A *strong inclusion* on a frame is a relation `⊳` satisfying six axioms that
abstract the well-below relation of a compactification. Strong inclusions on
`L` are in one-to-one correspondence with compactifications of `L`. -/

namespace Frame

/-- A **strong inclusion** on a frame `α` (Manuell §1.6). Abstracts the
well-below relation of a compactification; completely regular frames' `≺≺` is
a strong inclusion. -/
structure StrongInclusion (α : Type u) [Order.Frame α] where
  /-- The underlying relation. -/
  rel : α → α → Prop
  /-- Axiom 1: `x ≤ y ⊳ z ≤ w → x ⊳ w`. -/
  le_comp : ∀ {x y z w}, x ≤ y → rel y z → z ≤ w → rel x w
  /-- Axiom 2a: `⊥ ⊳ ⊥`. -/
  bot_rel_bot : rel ⊥ ⊥
  /-- Axiom 2b: `⊤ ⊳ ⊤`. -/
  top_rel_top : rel ⊤ ⊤
  /-- Axiom 2c: `⊳` preserves meets. -/
  inf_congr : ∀ {a b a' b'}, rel a b → rel a' b' → rel (a ⊓ a') (b ⊓ b')
  /-- Axiom 2d: `⊳` preserves joins. -/
  sup_congr : ∀ {a b a' b'}, rel a b → rel a' b' → rel (a ⊔ a') (b ⊔ b')
  /-- Axiom 3: `⊳ ⊆ ≺` (rather-below). -/
  to_ratherBelow : ∀ {x y}, rel x y → RatherBelow x y
  /-- Axiom 4: `⊳` interpolates. -/
  interpolates : ∀ {x y}, rel x y → ∃ z, rel x z ∧ rel z y
  /-- Axiom 5: pseudocomplement flip: `x ⊳ y → yᶜ ⊳ xᶜ`. -/
  compl_flip : ∀ {x y}, rel x y → rel (yᶜ) (xᶜ)
  /-- Axiom 6: every element is a join of its `⊳`-predecessors. -/
  join_covers : ∀ x : α, x = sSup {y | rel y x}

namespace StrongInclusion

variable {α : Type u} [Order.Frame α] (σ : StrongInclusion α)

theorem le {x y : α} (h : σ.rel x y) : x ≤ y :=
  RatherBelow.le_of_distrib (σ.to_ratherBelow h)

theorem bot_rel (x : α) : σ.rel ⊥ x :=
  σ.le_comp (le_refl ⊥) σ.bot_rel_bot bot_le

theorem rel_top (x : α) : σ.rel x ⊤ :=
  σ.le_comp le_top σ.top_rel_top (le_refl ⊤)

theorem mono_left {x x' y : α} (hx : x ≤ x') (h : σ.rel x' y) : σ.rel x y :=
  σ.le_comp hx h (le_refl y)

theorem mono_right {x y y' : α} (h : σ.rel x y) (hy : y ≤ y') : σ.rel x y' :=
  σ.le_comp (le_refl x) h hy

/-- If `x ⊳ y` and `x ⊳ y'`, then `x ⊳ y ⊓ y'`. -/
theorem rel_inf {x y y' : α} (h : σ.rel x y) (h' : σ.rel x y') :
    σ.rel x (y ⊓ y') :=
  σ.le_comp (le_inf le_rfl le_rfl) (σ.inf_congr h h') le_rfl

/-- If `x ⊳ y` and `x' ⊳ y`, then `x ⊔ x' ⊳ y`. -/
theorem sup_rel {x x' y : α} (h : σ.rel x y) (h' : σ.rel x' y) :
    σ.rel (x ⊔ x') y :=
  σ.le_comp le_rfl (σ.sup_congr h h') (sup_le le_rfl le_rfl)

/-- Two-step interpolation: between `x ⊳ y` we can insert two intermediates. -/
theorem interpolates₂ {x y : α} (h : σ.rel x y) :
    ∃ z₀ z₁, σ.rel x z₀ ∧ σ.rel z₀ z₁ ∧ σ.rel z₁ y := by
  obtain ⟨z, hxz, hzy⟩ := σ.interpolates h
  obtain ⟨w, hzw, hwy⟩ := σ.interpolates hzy
  exact ⟨z, w, hxz, hzw, hwy⟩

/-- Double pseudocomplement flip: `x ⊳ y → xᶜᶜ ⊳ yᶜᶜ`. -/
theorem compl_compl_mono {x y : α} (h : σ.rel x y) : σ.rel (xᶜᶜ) (yᶜᶜ) :=
  σ.compl_flip (σ.compl_flip h)

end StrongInclusion

/-- On a completely regular frame, `≺≺σ` is a strong inclusion. The six
Manuell axioms follow from: `CompletelyBelow.{ratherBelow, interpolates,
le_of_le_left, le_of_le_right, bot, self_top, inf_congr, sup_congr,
compl_flip}`, plus the `IsCompletelyRegularσFrame` witness for `join_covers`. -/
noncomputable def StrongInclusion.ofCompletelyRegular
    (α : Type u) [Order.Frame α] [IsCompletelyRegularσFrame α] :
    StrongInclusion α where
  rel := CompletelyBelow
  le_comp hxy hyz hzw :=
    (hyz.le_of_le_left hxy).le_of_le_right hzw
  bot_rel_bot := CompletelyBelow.bot
  top_rel_top := CompletelyBelow.self_top
  inf_congr := CompletelyBelow.inf_congr
  sup_congr := CompletelyBelow.sup_congr
  to_ratherBelow := CompletelyBelow.ratherBelow
  interpolates := CompletelyBelow.interpolates
  compl_flip := CompletelyBelow.compl_flip
  join_covers x := by
    apply le_antisymm
    · -- x ≤ sSup {y | y ≺≺σ x}: use the IsCompletelyRegularσFrame witness.
      obtain ⟨f, hf, hsup⟩ :=
        IsCompletelyRegularσFrame.exists_completely_below (α := α) x
      have hx_eq : x = ⨆ n, f n := hsup
      calc x = ⨆ n, f n := hx_eq
        _ ≤ sSup {y | CompletelyBelow y x} :=
          iSup_le (fun n => le_sSup (hf n))
    · exact sSup_le (fun y hy => hy.le)

end Frame
