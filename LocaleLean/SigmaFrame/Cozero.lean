/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Regular

/-!
# Manuell §1.7 — Cozero elements

An element `a` of a (σ-)frame is *cozero* if it is a countable σ-join of
elements completely below it.

```text
IsCozero a ↔ ∃ f : ℕ → α, (∀ n, f n ≺≺σ a) ∧ a = σSup f
```

Manuell observes (§1.7) that the cozero elements form a completely regular
sub-σ-frame `Coz L` of `L`, and that `Coz` is a functor with left adjoint
`ℌ` (the σ-ideal functor). The adjunction induces an equivalence between
completely regular Lindelöf frames and completely regular σ-frames.

This file builds the basic predicate `IsCozero` and the closure lemmas
making `Coz L` a sub-σ-frame: closed under `⊥`, `⊤`, finite meets, and
countable σ-joins.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.7.
-/

universe u

variable {α : Type u}

open SigmaFrame  -- for `≺≺σ`

/-- An element `a : α` is *cozero* if it is a countable σ-join of elements
completely below it. -/
def IsCozero [SigmaFrame α] (a : α) : Prop :=
  ∃ f : ℕ → α, (∀ n, CompletelyBelow (f n) a) ∧
    a = SigmaCompleteLattice.σSup f

namespace IsCozero

variable [SigmaFrame α]

/-- `⊥` is cozero (with the constant family at `⊥`). -/
theorem bot : IsCozero (⊥ : α) := by
  refine ⟨fun _ => ⊥, fun _ => CompletelyBelow.bot, ?_⟩
  simp

/-- `⊤` is cozero (with the constant family at `⊤`). -/
theorem top : IsCozero (⊤ : α) := by
  refine ⟨fun _ => ⊤, fun _ => CompletelyBelow.self_top, ?_⟩
  exact le_antisymm (SigmaCompleteLattice.le_σSup (fun _ => (⊤ : α)) 0) le_top

/-- Closure under binary meets: `a ⊓ b` is cozero whenever `a` and `b` are. -/
theorem inf {a b : α} (ha : IsCozero a) (hb : IsCozero b) :
    IsCozero (a ⊓ b) := by
  obtain ⟨f, hf, hfsup⟩ := ha
  obtain ⟨g, hg, hgsup⟩ := hb
  refine ⟨fun n => f n.unpair.1 ⊓ g n.unpair.2, ?_, ?_⟩
  · intro n
    exact (hf n.unpair.1).inf_congr (hg n.unpair.2)
  · apply le_antisymm
    · -- a ⊓ b ≤ σSup_m (f m.1 ⊓ g m.2): use σ-distributivity twice + reindex.
      rw [hfsup, hgsup, SigmaFrame.σSup_inf_eq]
      refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      rw [SigmaFrame.inf_σSup_eq]
      refine SigmaCompleteLattice.σSup_le _ _ (fun k => ?_)
      have hpair : (Nat.pair n k).unpair = (n, k) := Nat.unpair_pair n k
      have := SigmaCompleteLattice.le_σSup
        (fun m : ℕ => f m.unpair.1 ⊓ g m.unpair.2) (Nat.pair n k)
      rw [hpair] at this; exact this
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      have h1 : f n.unpair.1 ≤ a :=
        hfsup ▸ SigmaCompleteLattice.le_σSup _ _
      have h2 : g n.unpair.2 ≤ b :=
        hgsup ▸ SigmaCompleteLattice.le_σSup _ _
      exact inf_le_inf h1 h2

/-- Closure under countable σ-joins: a σSup of cozero elements is cozero. -/
theorem σSup {f : ℕ → α} (hf : ∀ n, IsCozero (f n)) :
    IsCozero (SigmaCompleteLattice.σSup f) := by
  classical
  -- For each n, pick a cozero witness `g n : ℕ → α` with f n = σSup_k g n k and g n k ≺≺σ f n.
  choose g hCB hEq using hf
  -- Reindex via Nat.unpair to get an ℕ-indexed family covering σSup f.
  refine ⟨fun n => g n.unpair.1 n.unpair.2, fun n => ?_, ?_⟩
  · exact (hCB n.unpair.1 n.unpair.2).le_of_le_right
      (SigmaCompleteLattice.le_σSup f n.unpair.1)
  · -- `σSup f = σSup_n (g n.unpair.1 n.unpair.2)`.
    apply le_antisymm
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      rw [hEq n]
      refine SigmaCompleteLattice.σSup_le _ _ (fun k => ?_)
      have hpair : (Nat.pair n k).unpair = (n, k) := Nat.unpair_pair n k
      have := SigmaCompleteLattice.le_σSup
        (fun m : ℕ => g m.unpair.1 m.unpair.2) (Nat.pair n k)
      rw [hpair] at this
      exact this
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      have h1 : g n.unpair.1 n.unpair.2 ≤ f n.unpair.1 := by
        rw [hEq n.unpair.1]
        exact SigmaCompleteLattice.le_σSup _ n.unpair.2
      exact h1.trans (SigmaCompleteLattice.le_σSup f n.unpair.1)

/-- Closure under binary joins: `a ⊔ b` is cozero whenever `a` and `b` are. -/
theorem sup {a b : α} (ha : IsCozero a) (hb : IsCozero b) :
    IsCozero (a ⊔ b) := by
  rw [SigmaCompleteLattice.sup_eq_σSup a b]
  exact σSup (fun n => match n with | 0 => ha | _ + 1 => hb)

end IsCozero

/-- The set of cozero elements of `α`. -/
def Coz (α : Type u) [SigmaFrame α] : Set α := {a | IsCozero a}

@[simp] theorem mem_Coz [SigmaFrame α] {a : α} : a ∈ Coz α ↔ IsCozero a := Iff.rfl

/-! ### σ-frame structure on `Coz α` -/

namespace Coz

variable [SigmaFrame α]

instance : Max ↥(Coz α) :=
  ⟨fun a b => ⟨a.1 ⊔ b.1, a.2.sup b.2⟩⟩

instance : Min ↥(Coz α) :=
  ⟨fun a b => ⟨a.1 ⊓ b.1, a.2.inf b.2⟩⟩

instance : Bot ↥(Coz α) := ⟨⟨⊥, IsCozero.bot⟩⟩

instance : Top ↥(Coz α) := ⟨⟨⊤, IsCozero.top⟩⟩

@[simp] theorem val_sup (a b : ↥(Coz α)) : (a ⊔ b).1 = a.1 ⊔ b.1 := rfl
@[simp] theorem val_inf (a b : ↥(Coz α)) : (a ⊓ b).1 = a.1 ⊓ b.1 := rfl
@[simp] theorem val_bot : (⊥ : ↥(Coz α)).1 = ⊥ := rfl
@[simp] theorem val_top : (⊤ : ↥(Coz α)).1 = ⊤ := rfl

instance : DistribLattice ↥(Coz α) :=
  Function.Injective.distribLattice Subtype.val Subtype.val_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : OrderBot ↥(Coz α) where
  bot_le a := show (⊥ : α) ≤ a.1 from bot_le

instance : OrderTop ↥(Coz α) where
  le_top a := show a.1 ≤ (⊤ : α) from le_top

instance : BoundedOrder ↥(Coz α) where

noncomputable instance : SigmaCompleteLattice ↥(Coz α) where
  σSup f := ⟨SigmaCompleteLattice.σSup (fun n => (f n).1),
    IsCozero.σSup (fun n => (f n).2)⟩
  le_σSup f n := by
    change (f n).1 ≤ @SigmaCompleteLattice.σSup α _ (fun n => (f n).1)
    exact SigmaCompleteLattice.le_σSup (fun n => (f n).1) n
  σSup_le f a h := by
    change @SigmaCompleteLattice.σSup α _ (fun n => (f n).1) ≤ a.1
    exact SigmaCompleteLattice.σSup_le (fun n => (f n).1) a.1 (fun n => h n)

@[simp] theorem val_σSup (f : ℕ → ↥(Coz α)) :
    (SigmaCompleteLattice.σSup f).1 =
      SigmaCompleteLattice.σSup (fun n => (f n).1) := rfl

noncomputable instance : SigmaFrame ↥(Coz α) where
  inf_σSup_le x f := by
    change x.1 ⊓ SigmaCompleteLattice.σSup (fun n => (f n).1) ≤
      SigmaCompleteLattice.σSup (fun n => x.1 ⊓ (f n).1)
    exact SigmaFrame.inf_σSup_le x.1 (fun n => (f n).1)

/-- The inclusion `Coz α ↪ α` as a σ-frame homomorphism. -/
noncomputable def valHom : ↥(Coz α) →σ α where
  toFun a := a.1
  map_σSup' _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

theorem valHom_injective : Function.Injective (valHom (α := α)) :=
  Subtype.val_injective

end Coz

/-! ### Complete regularity of Coz

The cozero elements of an arbitrary σ-frame form a completely regular
σ-frame. To restrict the completely-below relation we construct both
cozero intermediates and cozero separators. -/

section CozRegularity

variable [SigmaFrame α]

/-- In a completely regular σ-frame, every element is cozero. -/
theorem isCozero_of_completelyRegular [IsCompletelyRegularσFrame α] (a : α) :
    IsCozero a :=
  IsCompletelyRegularσFrame.exists_completely_below a

/-- In a completely regular σ-frame, Coz α is the whole type. -/
theorem coz_eq_univ [IsCompletelyRegularσFrame α] : Coz α = Set.univ :=
  Set.eq_univ_of_forall (isCozero_of_completelyRegular)

/-- `RatherBelow` in `↥(Coz α)` agrees with `RatherBelow` in `α`: the
ambient separator is cozero when every element is. -/
theorem Coz.ratherBelow_iff [IsCompletelyRegularσFrame α]
    (a b : ↥(Coz α)) :
    RatherBelow a b ↔ RatherBelow a.1 b.1 := by
  constructor
  · rintro ⟨z, hz1, hz2⟩
    exact ⟨z.1, congr_arg Subtype.val hz1, congr_arg Subtype.val hz2⟩
  · rintro ⟨z, hz1, hz2⟩
    refine ⟨⟨z, isCozero_of_completelyRegular z⟩, ?_, ?_⟩
    · exact Subtype.ext hz1
    · exact Subtype.ext hz2

open SigmaCompleteLattice

/-- Homomorphisms preserve complete approximation (Picado–Pultr V.5.8). -/
theorem CompletelyBelow.map {β : Type*} [SigmaFrame β] (h : α →σ β)
    {a b : α} (ab : CompletelyBelow a b) : CompletelyBelow (h a) (h b) := by
  refine ⟨fun x y => ∃ u v, CompletelyBelow u v ∧ h u = x ∧ h v = y,
    ⟨a, b, ab, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨u, v, rel, rfl, rfl⟩
    obtain ⟨w, d, e⟩ := rel.ratherBelow
    exact ⟨h w, by rw [← h.map_inf, d, h.map_bot], by rw [← h.map_sup, e, h.map_top]⟩
  rintro _ _ ⟨u, v, rel, rfl, rfl⟩
  obtain ⟨z, l, r⟩ := rel.interpolates
  exact ⟨h z, ⟨u, z, l, rfl, rfl⟩, z, v, r, rfl, rfl⟩

theorem IsCozero.map {β : Type*} [SigmaFrame β] (h : α →σ β)
    {a : α} (ha : IsCozero a) : IsCozero (h a) := by
  obtain ⟨f, hf, e⟩ := ha
  exact ⟨fun n => h (f n), fun n => (hf n).map h, (congrArg h e).trans (h.map_σSup _)⟩

/-- Picado–Pultr XIV.6.2.4(2) uses only a countable join. -/
theorem CompletelyBelow.cozero_interpolation {a b : α}
    (hab : CompletelyBelow a b) :
    ∃ c, CompletelyBelow a c ∧ CompletelyBelow c b ∧ IsCozero c := by
  obtain ⟨m, ham, hmb⟩ := hab.interpolates
  choose mid left right using fun x (hxm : CompletelyBelow x m) => hxm.interpolates
  let z : ℕ → {x : α // CompletelyBelow x m} :=
    Nat.rec ⟨a, ham⟩ (fun _ p => ⟨mid p.1 p.2, right p.1 p.2⟩)
  let f (n) := (z n).1
  have step (n) : CompletelyBelow (f n) (f (n+1)) := left (z n).1 (z n).2
  have below (n) := (step n).le_of_le_right (le_σSup f (n+1))
  exact ⟨σSup f, below 0, hmb.le_of_le_left (σSup_le f _ fun n => (z n).2.le), f, below, rfl⟩

/-- Reverse two separated cuts at a time. This works without
pseudocomplements, which may be unavailable in a σ-frame. -/
private theorem reverse_separation {x y u v : α} (xy : CompletelyBelow x y)
    (uy : u ⊓ y = ⊥) (vx : v ⊔ x = ⊤) : CompletelyBelow u v := by
  refine ⟨fun a b => ∃ p q, CompletelyBelow p q ∧ a ⊓ q = ⊥ ∧ b ⊔ p = ⊤,
    ⟨x, y, xy, uy, vx⟩, ?_, ?_⟩
  · rintro a b ⟨p, q, rel, d, t⟩
    exact ⟨p, bot_unique ((inf_le_inf_left a rel.le).trans d.le), t⟩
  rintro a b ⟨p, q, rel, d, t⟩
  obtain ⟨r, pr, rq⟩ := rel.interpolates
  obtain ⟨s, rs, sq⟩ := rq.interpolates
  obtain ⟨w, rw', sw⟩ := rs.ratherBelow
  exact ⟨w, ⟨s, q, sq, d, (sup_comm _ _).trans sw⟩,
    p, r, pr, (inf_comm _ _).trans rw', t⟩

/-- There are enough cozero separators even when the ambient σ-frame
has opens which are not cozero. -/
theorem CompletelyBelow.cozero_separator {a b : α} (hab : CompletelyBelow a b) :
    ∃ c : α, IsCozero c ∧ a ⊓ c = ⊥ ∧ b ⊔ c = ⊤ := by
  obtain ⟨x, ax, xb⟩ := hab.interpolates
  obtain ⟨y, xy, yb⟩ := xb.interpolates
  obtain ⟨u, yu, bu⟩ := yb.ratherBelow
  obtain ⟨v, av, xv⟩ := ax.ratherBelow
  have uv := reverse_separation xy ((inf_comm _ _).trans yu) ((sup_comm _ _).trans xv)
  obtain ⟨c, uc, cv, cz⟩ := uv.cozero_interpolation
  exact ⟨c, cz, bot_unique ((inf_le_inf_left a cv.le).trans av.le),
    top_unique (bu.ge.trans (sup_le_sup le_rfl uc.le))⟩

/-- Complete approximation both restricts and lifts along the cozero inclusion. -/
theorem Coz.completelyBelow_iff (a b : ↥(Coz α)) :
    CompletelyBelow a b ↔ CompletelyBelow a.1 b.1 := by
  refine ⟨fun h => h.map Coz.valHom, fun h => ?_⟩
  refine ⟨fun u v => CompletelyBelow u.1 v.1, h, ?_, ?_⟩
  · intro u v e
    obtain ⟨w, cz, d, t⟩ := e.cozero_separator
    exact ⟨⟨w, cz⟩, Subtype.ext d, Subtype.ext t⟩
  intro u v e
  obtain ⟨w, l, r, cz⟩ := e.cozero_interpolation
  exact ⟨⟨w, cz⟩, l, r⟩

/-- The cozero elements of any σ-frame form a completely regular σ-frame. -/
instance Coz.instIsCompletelyRegularσFrame : IsCompletelyRegularσFrame ↥(Coz α) where
  exists_completely_below a := by
    obtain ⟨f, hf, eq⟩ := a.property
    choose g left right good using fun n => (hf n).cozero_interpolation
    refine ⟨fun n => ⟨g n, good n⟩, fun n => (Coz.completelyBelow_iff _ a).mpr (right n), ?_⟩
    apply Subtype.ext
    change a.val = σSup g
    apply le_antisymm
    · rw [eq]
      exact σSup_le _ _ fun n => (left n).le.trans (le_σSup g n)
    exact σSup_le _ _ fun n => (right n).le

theorem Coz.completelyBelow_of_val {a b : ↥(Coz α)} (h : CompletelyBelow a.val b.val) :
    CompletelyBelow a b :=
  (Coz.completelyBelow_iff a b).mpr h

end CozRegularity

/-- The original frame-level result follows without using ambient regularity. -/
theorem Coz.instIsCompletelyRegularσFrame_frame [Order.Frame α]
    (_hCR : IsCompletelyRegularFrame α) : IsCompletelyRegularσFrame ↥(Coz α) :=
  inferInstance


/-- No regularity assumption on the ambient σ-frame is needed. -/
theorem Coz.completelyRegular (α : Type*) [SigmaFrame α] :
    IsCompletelyRegularσFrame ↥(Coz α) :=
  inferInstance
