/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.CountableCover
import Mathlib.Order.Bounds.OrderIso

/-! # Reconstruction from the order of a lower set

For a countably based σ-frame, any lower family P of sublocales closed
under countable joins determines the interval below its join. Its elements
are represented by lower sets of P closed under all joins existing in P.
The order-theoretic argument only needs generation by elements admitting
countable subcovers.
-/

namespace Order

/-- Lower sets closed under every existing join, including the empty
one. The definition makes sense before choosing any ambient lattice. -/
def BoundedJoinIdeal (P : Type*) [PartialOrder P] :=
  {I : Set P // IsLowerSet I ∧ ∀ S ⊆ I, ∀ x, IsLUB S x → x ∈ I}

namespace BoundedJoinIdeal
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

instance : PartialOrder (BoundedJoinIdeal P) := inferInstanceAs (PartialOrder (Subtype _))

/-- An order isomorphism transports all the relevant join conditions. -/
def pull (e : P ≃o Q) (I : BoundedJoinIdeal Q) : BoundedJoinIdeal P :=
  ⟨e ⁻¹' I.val, fun _ _ h ht => I.property.1 (e.monotone h) ht,
    fun _ sub _ hx => I.property.2 _ (Set.image_subset_iff.mpr sub) _ (e.isLUB_image'.mpr hx)⟩

def congr (e : P ≃o Q) : BoundedJoinIdeal P ≃o BoundedJoinIdeal Q where
  toFun := pull e.symm
  invFun := pull e
  left_inv I := Subtype.ext (Set.ext fun x => by
    change e.symm (e x) ∈ I.val ↔ x ∈ I.val
    rw [e.symm_apply_apply])
  right_inv I := Subtype.ext (Set.ext fun x => by
    change e (e.symm x) ∈ I.val ↔ x ∈ I.val
    rw [e.apply_symm_apply])
  map_rel_iff' := by
    intro I J
    change e.symm ⁻¹' I.val ⊆ e.symm ⁻¹' J.val ↔ I.val ⊆ J.val
    exact e.symm.surjective.preimage_subset_preimage_iff

section
variable {L : Type*} [CompleteLattice L] {P : Set L}

/-- Any upper bound in P puts the ambient join back in P. -/
theorem lub_of_bound (lower : IsLowerSet P) (S : Set P) {a : L}
    (ha : a ∈ P) (h : ∀ x ∈ S, x.val ≤ a) :
    ∃ p : P, IsLUB S p ∧ p.val = sSup (Subtype.val '' S) := by
  have le : sSup (Subtype.val '' S) ≤ a := sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  refine ⟨⟨_, lower le ha⟩, ⟨fun x hx => ?_, fun y hy => ?_⟩, rfl⟩
  · exact le_sSup (Set.mem_image_of_mem _ hx)
  exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)

/-- The trace of an ambient element on the pieces. -/
def trace (lower : IsLowerSet P) (a : L) : BoundedJoinIdeal P := by
  refine ⟨{x | x.val ≤ a}, fun _ _ h hx => le_trans h hx, ?_⟩
  intro S sub x hx
  obtain ⟨p, hp, eq⟩ := lub_of_bound lower S x.property (fun _ ht => hx.1 ht)
  change x.val ≤ a
  rw [hx.unique hp, eq]
  exact sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact sub hz)

/-- Read an ideal back as an ambient join. -/
noncomputable def realize (I : BoundedJoinIdeal P) : L := sSup (Subtype.val '' I.val)

theorem realize_mem (lower : IsLowerSet P) (I : BoundedJoinIdeal P)
    {S : Set L} (sub : S ⊆ Subtype.val '' I.val) (hs : sSup S ∈ P) :
    ∃ x ∈ I.val, x.val = sSup S := by
  let T : Set P := Subtype.val ⁻¹' S
  have incl : T ⊆ I.val := by
    intro x hx
    obtain ⟨y, hy, e⟩ := sub hx
    exact Subtype.ext e ▸ hy
  obtain ⟨x, hx, eq⟩ := lub_of_bound lower T hs (fun _ h => le_sSup h)
  refine ⟨x, I.property.2 T incl _ hx, eq.trans (congrArg sSup ?_)⟩
  refine Set.image_preimage_eq_of_subset ?_
  exact sub.trans (Set.image_subset_range _ _)

end
end BoundedJoinIdeal

/-- Elements admitting countable subcovers jointly detect the order. -/
def GeneratedByCountableSubcovers (L : Type*) [CompleteLattice L] : Prop :=
  ∀ a b : L, (∀ k, HasCountableSubcover k → k ≤ a → k ≤ b) → a ≤ b

namespace BoundedJoinIdeal
variable {L : Type*} [CompleteLattice L] {P : Set L}
variable (gen : GeneratedByCountableSubcovers L) (lower : IsLowerSet P)
  (closed : ∀ S ⊆ P, S.Countable → sSup S ∈ P)
include gen lower closed

/-- Below the join of P, every element is the join of its pieces. -/
theorem realize_trace {a : L} (ha : a ≤ sSup P) : (trace lower a).realize = a := by
  refine le_antisymm (sSup_le ?_) (gen _ _ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  intro k hk le
  obtain ⟨T, sub, ct, cov⟩ := hk P (le.trans ha)
  exact le_sSup ⟨⟨k, lower cov (closed T sub ct)⟩, le, rfl⟩

/-- Every intrinsic ideal is realized, even if the pieces do not cover top. -/
theorem trace_realize (I : BoundedJoinIdeal P) : trace lower I.realize = I := by
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro x hx
    let S := {y : P | y ∈ I.val ∧ y ≤ x}
    obtain ⟨p, hp, _⟩ := lub_of_bound lower S x.property (fun _ h => h.2)
    have mem := I.property.2 S (fun _ h => h.1) p hp
    apply I.property.1 _ mem
    change x.val ≤ p.val
    apply gen
    intro k hk le
    obtain ⟨T, sub, ct, cov⟩ := hk (Subtype.val '' I.val) (le.trans hx)
    have ht : T ⊆ P := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := sub hy
      exact z.property
    obtain ⟨z, hz, eq⟩ := realize_mem lower I sub (closed T ht ct)
    have kz : k ≤ z.val := cov.trans eq.ge
    let y : P := ⟨k, lower kz z.property⟩
    have hy : y ∈ S := ⟨I.property.1 (show y ≤ z from kz) hz, le⟩
    exact hp.1 hy
  exact fun x hx => le_sSup (Set.mem_image_of_mem _ hx)

/-- The part seen by the pieces, without any generation assumption on P. -/
noncomputable def intervalIso : Set.Iic (sSup P) ≃o BoundedJoinIdeal P where
  toFun a := trace lower a.val
  invFun I := ⟨I.realize, sSup_le (by rintro _ ⟨z, _, rfl⟩; exact le_sSup z.property)⟩
  left_inv a := Subtype.ext (realize_trace gen lower closed a.property)
  right_inv := trace_realize gen lower closed
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      change a.val ≤ b.val
      rw [← realize_trace gen lower closed a.property, ← realize_trace gen lower closed b.property]
      exact sSup_le_sSup (Set.image_mono h)
    exact fun h _ hx => le_trans hx h

/-- Reconstruction of the full lattice when the pieces cover top. -/
noncomputable def orderIso (cover : sSup P = ⊤) : L ≃o BoundedJoinIdeal P where
  toFun := trace lower
  invFun := realize
  left_inv _ := realize_trace gen lower closed (cover.symm ▸ le_top)
  right_inv := trace_realize gen lower closed
  map_rel_iff' := by
    intro a b
    exact (intervalIso gen lower closed).map_rel_iff
      (a := ⟨a, by simp [cover]⟩) (b := ⟨b, by simp [cover]⟩)

/-- Universal property. A monotone map on the pieces extends uniquely
to an arbitrary-join homomorphism iff it preserves all existing joins. -/
theorem extends_iff {M : Type*} [CompleteLattice M] (cover : sSup P = ⊤)
    (f : P → M) (mono : Monotone f) :
    (∃! F : sSupHom L M, ∀ p : P, F p.val = f p) ↔
    ∀ S : Set P, ∀ p, IsLUB S p → f p = sSup (f '' S) := by
  constructor
  · rintro ⟨F, hf, _⟩ S p hp
    obtain ⟨q, hq, eq⟩ := lub_of_bound lower S p.property (fun _ h => hp.1 h)
    rw [← hf, hp.unique hq, eq, map_sSup, Set.image_image]
    exact congrArg sSup (Set.image_congr (fun x _ => hf x))
  intro preserves
  let e := orderIso gen lower closed cover
  let I (b : M) : BoundedJoinIdeal P := by
    refine ⟨{p | f p ≤ b}, fun _ _ h hx => (mono h).trans hx, ?_⟩
    intro S sub p hp
    change f p ≤ b
    rw [preserves S p hp]
    exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact sub hx)
  let g (a : L) := sSup (f '' (e a).val)
  have adj : GaloisConnection g (fun b => e.symm (I b)) := by
    intro a b
    change g a ≤ b ↔ a ≤ e.symm (I b)
    rw [e.le_symm_apply]
    exact ⟨fun h _ hx => (le_sSup (Set.mem_image_of_mem _ hx)).trans h,
      fun h => sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h hx)⟩
  let F : sSupHom L M := ⟨g, fun S => adj.l_sSup.trans sSup_image.symm⟩
  have hf (p : P) : F p.val = f p := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact mono (show x ≤ p from hx)
    exact le_sSup (Set.mem_image_of_mem f (show p ∈ (e p.val).val from le_rfl))
  refine ⟨F, hf, fun G hg => sSupHom.ext fun a => ?_⟩
  have eq : sSup (Subtype.val '' (e a).val) = a := e.symm_apply_apply a
  rw [← eq, map_sSup, map_sSup, Set.image_image, Set.image_image]
  exact congrArg sSup (Set.image_congr (fun p _ => (hg p).trans (hf p).symm))

end BoundedJoinIdeal
end Order

theorem SigmaFrame.HasCountableBasis.generated {X : Type*} [SigmaFrame X]
    (basis : SigmaFrame.HasCountableBasis X) :
    Order.GeneratedByCountableSubcovers (SigmaSublocale X) :=
  fun _ _ h => SigmaSublocale.le_of_clear_principal_le basis
    (fun u => h _ (SigmaSublocale.clear_principal_countable basis u))
