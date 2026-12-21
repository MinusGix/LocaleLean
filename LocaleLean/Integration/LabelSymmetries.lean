/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IdealLabels

/-! # Isomorphisms with prescribed action at the missing points

Order isomorphisms of the zero pieces extend uniquely for the specified
correspondence between atoms precisely when the ideal labels match up
to bounded changes.
-/

open SigmaValuation
noncomputable section
namespace Order.AtomFamily
open BoundedJoinIdeal
variable {ι L : Type*} [Coframe L] {r : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
variable {V : ι → L} (f : Independent r) (s : Singles r V)
variable {M : Type*} [Coframe M] {t W : ι → M} (d : ComplementedBasis M)
  (c : ∀ i, IsAtom (t i)) (g : Independent t) (u : Singles t W)
  (e : ↥(zeros r) ≃o ↥(zeros t))

def Matches (e : ↥(zeros r) ≃o ↥(zeros t)) (V : ι → L) (W : ι → M) :=
  ∀ i, ModBound (congr e (labels r V i)) (labels t W i)

def Extends (e : ↥(zeros r) ≃o ↥(zeros t)) (H : L ≃o M) :=
  (∀ x : zeros r, H x.val = (e x).val) ∧ ∀ i, H (r i) = t i

def transport (e : ↥(zeros r) ≃o ↥(zeros t)) :=
  (congr e).prodCongr (OrderIso.refl (Set ι))

include d c g s u in
theorem matches_iff : Matches e V W ↔
    ∀ I : BoundedJoinIdeal (zeros r), present r I.realize = present t (congr e I).realize := by
  have k (i) : IsComplemented (congr e (labels r V i)) := by
    obtain ⟨D,h⟩ := complemented_label s i
    exact ⟨_,(congr e).isCompl_iff.mp h⟩
  have m (i) : ModBound (congr e (labels r V i)) (labels t W i) ↔
      ∀ I : BoundedJoinIdeal (zeros r), i ∈ present r I.realize ↔
        i ∈ present t (congr e I).realize := by
    rw [modBound_iff d c g (k i) (complemented_label u i),(congr e).surjective.forall]
    apply forall_congr'
    intro I
    rw [← imposed s,← imposed u]
    change _ ↔ ((¬ ∃ p, principal p = I ⊓ labels r V i) ↔
      ¬ ∃ q, principal q = congr e I ⊓ labels t W i)
    rw [← (congr e).map_inf,principal_congr,not_iff_not]
  exact ⟨fun h I => Set.ext fun i => (m i).mp (h i) I,
    fun h i => (m i).mpr (fun I => Set.ext_iff.mp (h I) i)⟩

theorem reads {H : L ≃o M} (h : Extends e H) (A : L) :
    read t (H A) = transport e (read r A) := by
  refine Prod.ext (Subtype.ext (Set.ext fun y => ?_)) (Set.ext fun i => ?_)
  · obtain ⟨x,rfl⟩ := e.surjective y
    change (e x).val ≤ H A ↔ (e.symm (e x)).val ≤ A
    rw [← h.1,e.symm_apply_apply,H.le_iff_le]
  change t i ≤ H A ↔ r i ≤ A
  rw [← h.2,H.le_iff_le]

theorem realize_congr {H : L ≃o M} (h : Extends e H) (I : BoundedJoinIdeal (zeros r)) :
    H I.realize = (congr e I).realize := by
  apply eq_of_forall_ge_iff
  intro Y
  rw [← H.le_symm_apply,(gc_realize_trace (lower r) _ _),
    (gc_realize_trace (lower t) _ _),← (congr e).le_iff_le]
  have k := congrArg Prod.fst (reads e h (H.symm Y))
  rw [H.apply_symm_apply] at k
  exact iff_of_eq (congrArg (fun J => congr e I ≤ J) k.symm)

include d c g s u in
theorem matched {H : L ≃o M} (h : Extends e H) : Matches e V W := by
  apply (matches_iff s d c g u e).mpr
  intro I
  rw [← realize_congr e h]
  exact (congrArg Prod.snd (reads e h I.realize)).symm

theorem index_iff (s : Singles r V) (i j : ι) : r j ≤ r i ↔ j = i := by
  have m : r i ≤ V i := (s i).2.ge rfl
  exact ⟨fun l => (s i).2.le (l.trans m),by rintro rfl; exact le_rfl⟩

include b a f s d c g u

theorem transport_range (h : Matches e V W) (z) :
    z ∈ Set.range (read r) ↔ transport e z ∈ Set.range (read t) := by
  obtain ⟨I,S⟩ := z
  change (∃ A, read r A = (I,S)) ↔ ∃ B, read t B = (congr e I,S)
  rw [pair b a f s,pair d c g u,imposed s,imposed u,(matches_iff s d c g u e).mp h I]

theorem extension_iff : (∃! H, Extends e H) ↔ Matches e V W := by
  refine ⟨fun h => matched s d c g u e h.choose_spec.1,fun h => ?_⟩
  have k (A) : ∃ B, read t B = transport e (read r A) :=
    (transport_range b a f s d c g u e h _).mp (Set.mem_range_self A)
  choose F p using k
  have l {A B : L} : F A ≤ F B ↔ A ≤ B := by
    rw [← read_le d c,p,p,(transport e).le_iff_le,read_le b a]
  have sur : Function.Surjective F := by
    intro B
    obtain ⟨z,hz⟩ := (transport e).surjective (read t B)
    obtain ⟨A,k⟩ := (transport_range b a f s d c g u e h z).mpr
      (hz.symm ▸ Set.mem_range_self B)
    have m := (p A).trans ((congrArg _ k).trans hz)
    exact ⟨A,le_antisymm ((read_le d c).mp m.le) ((read_le d c).mp m.ge)⟩
  let H := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F (fun _ _ => l)) sur
  have id (A B) (t' : read t B = transport e (read r A)) : B = H A := by
    have j := t'.trans (p A).symm
    exact le_antisymm ((read_le d c).mp j.le) ((read_le d c).mp j.ge)
  refine ⟨H,⟨fun x => (id _ _ ?_).symm,fun i => (id _ _ ?_).symm⟩,?_⟩
  · exact Prod.ext (congr_principal e x).symm (Set.ext fun i =>
      iff_of_false ((e x).property i) (x.property i))
  · refine Prod.ext ((trace_empty c i).trans ?_) (Set.ext fun j => ?_)
    · change ⊥ = congr e (trace (lower r) (r i))
      rw [trace_empty a,(congr e).map_bot]
    exact (index_iff u i j).trans (index_iff s i j).symm
  intro K m
  exact OrderIso.ext (funext fun A => id _ _ (reads e m A))

end Order.AtomFamily
end
