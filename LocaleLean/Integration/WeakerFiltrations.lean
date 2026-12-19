/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalFiltration

/-! # Omitting finite tests without losing any common convergence cover

Given a generating base, every extension can be made locally
equivalent to a smaller extension omitting any specified new
finite test. There is a descending sequence of such extensions
whose common finite tests are precisely the starting ones.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F G H : ObservationFiltration μ} {U D : X}

/-- The effect of one clopen test can be confined to finite patches
of an increasing cover, even when no one finite stage decides it. -/
theorem Generates.exhaust (g : F.Generates) (cl : IsComplemented D) :
    ∃ W : ℕ → X, Monotone W ∧ σSup W = ⊤ ∧
      ∀ i, F.FiniteTest (W i) ∧ F.FiniteTest (D ⊓ W i) := by
  obtain ⟨E, c⟩ := cl
  obtain ⟨A, ma, ea, da⟩ := (g D).approx
  obtain ⟨B, mb, eb, db⟩ := (g E).approx
  refine ⟨fun i => A i ⊔ B i, fun _ _ le => sup_le_sup (ma le) (mb le), top_unique ?_, fun i => ?_⟩
  · rw [← c.sup_eq_top, ← ea, ← eb]
    exact sup_le (σSup_le_σSup fun _ => le_sup_left) (σSup_le_σSup fun _ => le_sup_right)
  refine ⟨FiniteTest.sup (da i) (db i), ?_⟩
  have left := (le_σSup A i).trans ea.le
  have right := (le_σSup B i).trans eb.le
  rw [inf_sup_left, inf_eq_right.mpr left, (c.disjoint.mono_right right).eq_bot, sup_bot_eq]
  exact da i

namespace Restricted
variable {W : ℕ → X} (mono : Monotone W) (finite : ∀ n, F.FiniteTest (W n))

def Outside (F : ObservationFiltration μ) (W : ℕ → X) (U : X) :=
  ∃ n, F.FiniteTest (U ⊔ W n)

include mono finite

theorem joint {U V : X} (u : Outside F W U) (v : Outside F W V) :
    Outside F W (U ⊓ V) ∧ Outside F W (U ⊔ V) := by
  obtain ⟨m, um⟩ := u
  obtain ⟨n, vn⟩ := v
  let k := max m n
  have left := um.sup (finite k)
  have right := vn.sup (finite k)
  rw [sup_assoc, sup_eq_right.mpr (mono (le_max_left _ _))] at left
  rw [sup_assoc, sup_eq_right.mpr (mono (le_max_right _ _))] at right
  refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
  · rw [sup_inf_right]
    exact left.inf right
  simpa only [k, sup_sup_sup_comm U (W (max m n)) V (W (max m n)), sup_idem] using left.sup right

omit mono in
theorem opposite {U V : X} (u : Outside F W U) (c : IsCompl U V) : Outside F W V := by
  obtain ⟨i, h⟩ := u
  obtain ⟨K, d⟩ := (finite i).complemented
  have known := (h.opposite (c.sup_inf d)).sup (finite i)
  rw [sup_inf_right, d.symm.sup_eq_top, inf_top_eq] at known
  exact ⟨i, known⟩

end Restricted

variable (faith : Random.IsFaithful μ)
include faith in
theorem restrict_to_cover (le : F.Subordinate G) {W : ℕ → X}
    (mono : Monotone W) (cov : σSup W = ⊤) (finite : ∀ n, F.FiniteTest (W n)) :
    ∃ H, F.Subordinate H ∧ H.Subordinate G ∧ G.LocallySubordinate H ∧
      ∀ U, H.FiniteTest U ↔ G.FiniteTest U ∧ Restricted.Outside F W U := by
  obtain ⟨H, left, right, spec⟩ := intermediate faith F (G := G)
    (fun U => G.FiniteTest U ∧ Restricted.Outside F W U)
    (fun U u => ⟨subordinate_iff.mp le U u, 0, u.sup (finite 0)⟩) (fun _ h => h.1)
    (fun h c => ⟨h.1.opposite c, Restricted.opposite finite h.2 c⟩)
    (fun u v => ⟨u.1.inf v.1, (Restricted.joint mono finite u.2 v.2).1⟩)
    (fun u v => ⟨u.1.sup v.1, (Restricted.joint mono finite u.2 v.2).2⟩)
  refine ⟨H, left, right, ⟨W, cov, fun i U u => (spec _).mpr
    ⟨u.inf (subordinate_iff.mp le _ (finite i)), i, ?_⟩⟩, spec⟩
  rw [sup_eq_right.mpr inf_le_right]
  exact finite i

include faith in
theorem omit_finite (g : F.Generates) (le : F.Subordinate G) (fresh : ¬ F.FiniteTest D) :
    ∃ H, F.Subordinate H ∧ H.Subordinate G ∧ G.LocallySubordinate H ∧ ¬ H.FiniteTest D := by
  by_cases d : G.FiniteTest D
  · obtain ⟨W, mono, full, ok⟩ := g.exhaust d.complemented
    obtain ⟨H, lo, hi, same, spec⟩ := restrict_to_cover faith le mono full fun i => (ok i).1
    refine ⟨H, lo, hi, same, fun test => fresh ?_⟩
    obtain ⟨i, out⟩ := ((spec _).mp test).2
    obtain ⟨K, c⟩ := (ok i).1.complemented
    have inside := (ok i).2
    have all := inside.sup (out.inf ((ok i).1.opposite c))
    rw [inf_sup_right, c.inf_eq_bot, sup_bot_eq, ← inf_sup_left, c.sup_eq_top, inf_top_eq] at all
    exact all
  exact ⟨G, le, .refl _, (Subordinate.refl G).locally, d⟩

include faith in
/-- Each term retains all the local information of G. A finite
test common to the entire sequence already comes from F. -/
theorem descending (g : F.Generates) (le : F.Subordinate G) :
    ∃ H : ℕ → ObservationFiltration μ, H 0 = G ∧
      (∀ i, (H (i+1)).Subordinate (H i)) ∧
      (∀ i, F.Subordinate (H i) ∧ (H i).Subordinate G ∧ G.LocallySubordinate (H i)) ∧
      ∀ U, F.FiniteTest U ↔ ∀ i, (H i).FiniteTest U := by
  obtain ⟨T, _, enum⟩ := G.enumerate
  let I := {L : ObservationFiltration μ //
    F.Subordinate L ∧ L.Subordinate G ∧ G.LocallySubordinate L}
  have aux (i : ℕ) (L : I) : ∃ M : I, M.val.Subordinate L.val ∧
      (M.val.FiniteTest (T i) → F.FiniteTest (T i)) := by
    by_cases old : F.FiniteTest (T i)
    · exact ⟨L, .refl _, fun _ => old⟩
    obtain ⟨M, lo, hi, loc, miss⟩ := omit_finite faith g L.property.1 old
    exact ⟨⟨M, lo, hi.trans L.property.2.1, L.property.2.2.trans loc⟩,
      hi, fun test => (miss test).elim⟩
  choose step sub force using aux
  let H : ℕ → I := Nat.rec ⟨G, le, .refl _, (Subordinate.refl G).locally⟩ step
  refine ⟨fun n => (H n).val, rfl, fun i => sub i (H i), fun i => (H i).property, fun U =>
    ⟨fun h i => subordinate_iff.mp (H i).property.1 U h, fun common => ?_⟩⟩
  obtain ⟨i, rfl⟩ := enum U (common 0)
  exact force i (H i) (common (i+1))

include faith in
/-- This applies to any goal preserved by the local comparison
of presentations, including arbitrary collections of common
convergence requirements. -/
theorem strict_weakening (g : F.Generates) (P : ObservationFiltration μ → Prop)
    (stable : ∀ L, G.LocallySubordinate L → P L) (base : ¬ P F) (le : F.Subordinate G) :
    ∃ H, F.Subordinate H ∧ H.Subordinate G ∧ ¬ G.Subordinate H ∧ P H := by
  have gap : ¬ G.Subordinate F := fun h => base (stable F h.locally)
  rw [subordinate_iff] at gap
  push Not at gap
  obtain ⟨U, new, miss⟩ := gap
  obtain ⟨H, lo, hi, loc, bad⟩ := omit_finite faith g le miss
  exact ⟨H, lo, hi, fun back => bad (subordinate_iff.mp back _ new), stable H loc⟩

variable [IsFiniteValuation μ]
include faith in
theorem no_minimal_common (g : F.Generates) (fit : IsFitted X) {x : L¹ₗ μ}
    (base : ¬ F.CommonDeadlines (F.prices x)) (le : F.Subordinate G)
    (sol : G.CommonDeadlines (G.prices x)) :
    ∃ H, F.Subordinate H ∧ H.Subordinate G ∧ ¬ G.Subordinate H ∧
      H.CommonDeadlines (H.prices x) :=
  strict_weakening faith g (fun L => L.CommonDeadlines (L.prices x))
    (fun _ h => sol.localize (le.generates g) fit faith h) base le

end
end LocaleLean.Integration.ObservationFiltration
