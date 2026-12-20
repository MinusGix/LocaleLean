/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointMarks

/-! # Ideal labels up to bounded differences

The required incidence of a point depends only on a complemented
ideal up to a bounded error. Conversely these incidences determine
the ideal up to exactly this equivalence.
-/

open SigmaValuation
noncomputable section
namespace Order.AtomFamily
open BoundedJoinIdeal
variable {ι L : Type*} [Coframe L] {r : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
variable {V : ι → L} (f : Independent r) (s : Singles r V)
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def ModBound (J K : BoundedJoinIdeal P) :=
  (∃ p, J ≤ K ⊔ principal p) ∧ (∃ q, K ≤ J ⊔ principal q)

theorem principal_congr (e : P ≃o Q) (I : BoundedJoinIdeal P) :
    (∃ q, principal q = congr e I) ↔ ∃ p, principal p = I := by
  constructor
  · rintro ⟨q,t⟩
    obtain ⟨p,rfl⟩ := e.surjective q
    exact ⟨p,(congr e).injective ((congr_principal e p).trans t)⟩
  rintro ⟨p,rfl⟩
  exact ⟨e p,(congr_principal e p).symm⟩

theorem complemented_label (s : Singles r V) (i) : IsComplemented (labels r V i) := by
  obtain ⟨W,c⟩ := (s i).1
  exact ⟨_,(trace_coframe (lower r)).isCompl c⟩

include a

theorem zeros_sup {U W : L} (l : U ∈ zeros r) (k : W ∈ zeros r) : U ⊔ W ∈ zeros r :=
  fun i t => ((atom_or (a i)).mp t).elim (l i) (k i)

include b f
variable {I J K : BoundedJoinIdeal (zeros r)}

theorem distribute (I J K : BoundedJoinIdeal (zeros r)) :
    I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  have d := trace_coframe (lower r)
  have t := congrArg (trace (lower r)) (inf_sup_left I.realize J.realize K.realize)
  simpa only [d.map_inf,d.map_sup,realized b a f] using t

theorem controlled (t : ∃ p, J ≤ K ⊔ principal p)
    (h : ∃ q, principal q = I ⊓ K) : ∃ q, principal q = I ⊓ J := by
  obtain ⟨p,l⟩ := t
  apply (bounded_iff (lower r) _).mp
  have k : I ⊓ J ≤ I ⊓ K ⊔ principal p :=
    (inf_le_inf_left I l).trans ((distribute b a f _ _ _).le.trans
      (sup_le_sup_left inf_le_right _))
  have g := gc_realize_trace (lower r)
  apply lower r (g.monotone_l k)
  rw [g.l_sup,realize_principal]
  exact zeros_sup a ((bounded_iff (lower r) _).mpr h) p.property

theorem control_of_tests (k : IsComplemented K)
    (t : ∀ I, (∃ p, principal p = I ⊓ K) → ∃ q, principal q = I ⊓ J) :
    ∃ p, J ≤ K ⊔ principal p := by
  obtain ⟨D,d⟩ := k
  have h : ∃ p : zeros r, principal p = ⊥ :=
    ⟨⟨⊥,fun i l => (a i).ne_bot (bot_unique l)⟩,bot_unique
      (principal_le_iff.mpr ((mem_bot_iff _).mpr (fun _ => bot_le)))⟩
  obtain ⟨p,e⟩ := t D (d.symm.inf_eq_bot.symm ▸ h)
  refine ⟨p,?_⟩
  calc
    J = J ⊓ (K ⊔ D) := by rw [d.sup_eq_top,inf_top_eq]
    _ = J ⊓ K ⊔ J ⊓ D := distribute b a f _ _ _
    _ ≤ K ⊔ principal p := sup_le_sup inf_le_right (by rw [e,inf_comm])

theorem modBound_iff (j : IsComplemented J) (k : IsComplemented K) :
    ModBound J K ↔ ∀ I, (∃ p, principal p = I ⊓ J) ↔ ∃ q, principal q = I ⊓ K :=
  ⟨fun t _ => ⟨controlled b a f t.2,controlled b a f t.1⟩,
    fun t => ⟨control_of_tests b a f k (fun I => (t I).mpr),
      control_of_tests b a f j (fun I => (t I).mp)⟩⟩

theorem same_labels {W : ι → L} (v : Singles r V) (w : Singles r W) (i) :
    ModBound (labels r V i) (labels r W i) := by
  apply (modBound_iff b a f (complemented_label v i) (complemented_label w i)).mpr
  intro I
  exact not_iff_not.mp (Set.ext_iff.mp ((imposed v I).trans (imposed w I).symm) i)

end Order.AtomFamily
end
