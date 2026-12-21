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

In a completely regular σ-frame, every element is cozero (the definitions of
`IsCompletelyRegularσFrame` and `IsCozero` are identical). Hence `Coz α ≃ α`
and the completely regular instance transfers trivially.

For an arbitrary frame the interpolation argument below supplies cozero
separators directly. -/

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

/-- `CompletelyBelow` in `↥(Coz α)` agrees with `CompletelyBelow` in `α`
when the ambient σ-frame is completely regular. -/
theorem Coz.completelyBelow_iff [IsCompletelyRegularσFrame α]
    (a b : ↥(Coz α)) :
    CompletelyBelow a b ↔ CompletelyBelow a.1 b.1 := by
  constructor
  · rintro ⟨R, hab, hsub, hint⟩
    refine ⟨fun x y => ∃ (a' : ↥(Coz α)) (b' : ↥(Coz α)),
        R a' b' ∧ x = a'.1 ∧ y = b'.1,
      ⟨a, b, hab, rfl, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨a', b', hR, rfl, rfl⟩
      exact (Coz.ratherBelow_iff a' b').mp (hsub a' b' hR)
    · rintro x y ⟨a', b', hR, rfl, rfl⟩
      obtain ⟨z, h1, h2⟩ := hint a' b' hR
      exact ⟨z.1, ⟨a', z, h1, rfl, rfl⟩, ⟨z, b', h2, rfl, rfl⟩⟩
  · rintro ⟨R, hab, hsub, hint⟩
    refine ⟨fun a' b' => R a'.1 b'.1, hab, ?_, ?_⟩
    · intro a' b' hR
      exact (Coz.ratherBelow_iff a' b').mpr (hsub a'.1 b'.1 hR)
    · intro a' b' hR
      obtain ⟨z, h1, h2⟩ := hint a'.1 b'.1 hR
      exact ⟨⟨z, isCozero_of_completelyRegular z⟩, h1, h2⟩

/-- `Coz α` is completely regular when `α` is a completely regular σ-frame. -/
noncomputable instance Coz.instIsCompletelyRegularσFrame
    [IsCompletelyRegularσFrame α] :
    IsCompletelyRegularσFrame ↥(Coz α) where
  exists_completely_below a := by
    obtain ⟨f, hf, hsup⟩ := isCozero_of_completelyRegular a.1
    refine ⟨fun n => ⟨f n, isCozero_of_completelyRegular (f n)⟩, ?_, ?_⟩
    · intro n
      exact (Coz.completelyBelow_iff _ a).mpr (hf n)
    · apply Subtype.ext
      simp [hsup]

end CozRegularity

/-! ### Cozero elements of any frame form a completely regular σ-frame -/

section CozFrameRegularity

variable [Order.Frame α]

/-- **Cozero interpolation** (Picado–Pultr VI.6.2.4(2)): if `a ≺≺ b` in a
frame, there exists a **cozero** `c` with `a ≺≺ c ≺≺ b`.

Proof: interpolate `a ≺≺ m ≺≺ b`, then build an ascending chain
`z₀ ≤ z₁ ≤ z₂ ≤ ⋯ ≤ m` by repeatedly interpolating the right half of
`[zₙ, m]`. Take `c = ⨆ₙ zₙ`. Then `a ≺≺ z₀ ≤ c` gives `a ≺≺ c`;
`c ≤ m ≺≺ b` gives `c ≺≺ b`; and each `zₙ ≺≺ zₙ₊₁ ≤ c` gives
`zₙ ≺≺ c`, so `c = ⨆ₙ zₙ` is cozero. -/
theorem CompletelyBelow.cozero_interpolation {a b : α}
    (hab : CompletelyBelow a b) :
    ∃ c, CompletelyBelow a c ∧ CompletelyBelow c b ∧ IsCozero c := by
  classical
  obtain ⟨m, ham, hmb⟩ := hab.interpolates
  -- Pick interpolation witnesses.
  choose mid hmid_left hmid_right using
    (fun x (hxm : CompletelyBelow x m) => hxm.interpolates)
  -- Build ascending chain via Nat.rec.
  let chainData : ℕ → {x : α // CompletelyBelow x m} :=
    Nat.rec ⟨a, ham⟩ (fun _ prev => ⟨mid prev.1 prev.2, hmid_right prev.1 prev.2⟩)
  let z : ℕ → α := fun n => (chainData n).1
  have hz_cb_succ : ∀ n, CompletelyBelow (z n) (z (n + 1)) :=
    fun n => hmid_left (chainData n).1 (chainData n).2
  have hz_le_m : ∀ n, z n ≤ m :=
    fun n => (chainData n).2.ratherBelow.le_of_distrib
  -- c = ⨆ n, z n.
  refine ⟨⨆ n, z n, ?_, ?_, ?_⟩
  · -- a ≺≺ c: z 0 = a ≺≺ z 1 ≤ c.
    exact (hz_cb_succ 0).le_of_le_right (le_iSup z 1)
  · -- c ≺≺ b: c ≤ m ≺≺ b.
    exact hmb.le_of_le_left (iSup_le (fun n => hz_le_m n))
  · -- c is cozero: z n ≺≺ z (n+1) ≤ c, hence z n ≺≺ c; c = σSup z.
    exact ⟨z, fun n => (hz_cb_succ n).le_of_le_right (le_iSup z (n + 1)), rfl⟩

open SigmaCompleteLattice

/-- Lift the ambient relation by finding cozero separators. -/
theorem Coz.completelyBelow_of_val {a b : ↥(Coz α)} (h : CompletelyBelow a.val b.val) :
    CompletelyBelow a b := by
  refine ⟨fun x y => CompletelyBelow x.val y.val, h, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨m, hxm, hmy⟩ := hxy.interpolates
    obtain ⟨z, hmz, hzx, cz⟩ := hxm.compl_flip.cozero_interpolation
    obtain ⟨w, mw, yw⟩ := hmy.ratherBelow
    have wz : w ≤ z := le_trans
      (disjoint_iff.mpr ((inf_comm w m).trans mw)).le_compl_right
      hmz.ratherBelow.le_of_distrib
    refine ⟨⟨z, cz⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact bot_unique ((inf_le_inf_left x.val hzx.ratherBelow.le_of_distrib).trans
        (inf_compl_self x.val).le)
    · exact top_unique (yw.ge.trans (sup_le_sup_left wz y.val))
  · intro x y hxy
    obtain ⟨c, hxc, hcy, hc⟩ := hxy.cozero_interpolation
    exact ⟨⟨c, hc⟩, hxc, hcy⟩

/-- No regularity assumption on the ambient frame is needed. -/
theorem Coz.completelyRegular (α : Type*) [Order.Frame α] :
    IsCompletelyRegularσFrame ↥(Coz α) where
  exists_completely_below a := by
    obtain ⟨f, hf, eq⟩ := a.property
    choose g fg ga cg using fun n => (hf n).cozero_interpolation
    refine ⟨fun n => ⟨g n, cg n⟩, fun n => Coz.completelyBelow_of_val (ga n), Subtype.ext ?_⟩
    change a.val = σSup g
    apply le_antisymm
    · exact eq.le.trans (σSup_le _ _ fun n =>
        (fg n).ratherBelow.le_of_distrib.trans (le_σSup g n))
    · exact σSup_le _ _ fun n => (ga n).ratherBelow.le_of_distrib

/-- Specialization for completely regular ambient frames. -/
theorem Coz.instIsCompletelyRegularσFrame_frame (_hCR : IsCompletelyRegularFrame α) :
    IsCompletelyRegularσFrame ↥(Coz α) :=
  Coz.completelyRegular α

end CozFrameRegularity
