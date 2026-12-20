/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClopenThinning
import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.Adherence

/-! # Avoiding one sublocale with no nonempty Gδ part

Start with an open neighbourhood k. Countably many requirements can
be imposed on a smaller neighbourhood of the sublocale, provided they
survive outside the successive clopen approximations to k.
-/

open SigmaCompleteLattice LocaleLean.Integration
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] {T Y Z : SigmaSublocale X}

/-- No nonempty countable intersection of opens lies inside T. -/
def NoGDeltaPart (T : SigmaSublocale X) : Prop := ∀ Y ≤ T, IsGDelta Y → Y = ⊥

theorem NoGDeltaPart.mono (h : NoGDeltaPart T) (l : Y ≤ T) : NoGDeltaPart Y :=
  fun _ w => h _ (w.trans l)

theorem NoGDeltaPart.omit_test (h : NoGDeltaPart T) (fit : IsFitted X)
    (g : IsGDelta Y) (n : Y ≠ ⊥) : ∃ u, T ≤ openSub u ∧ ¬ Y ≤ openSub u := by
  by_contra k
  exact n (h _ (fit T Y fun u l => Classical.byContradiction fun t => k ⟨u,l,t⟩) g)

theorem IsGDelta.cut (fit : IsFitted X) (g : IsGDelta Y) (c : IsComplemented Z) :
    IsGDelta (Y ⊓ Z) :=
  (gdelta_iff_dual_lindelof fit _).mpr
    (g.dual_lindelof.sup (gdelta_of_complemented fit c).dual_lindelof)

/-- Interleave a cover of T with finite intersections of open
neighbourhoods. This uses the special distribution law for open joins. -/
theorem diagonal_neighbourhood (C V : ℕ → X) (m : Monotone C)
    (g : T ≤ openSub (σSup C)) (t : ∀ i, T ≤ openSub (V i)) :
    ∃ W, T ≤ openSub W ∧ ∀ i, W ≤ V i ⊔ C i := by
  let F : ℕ → X := Nat.rec ⊤ fun n u => u ⊓ V n
  have a (n : ℕ) : T ≤ openSub (F n) := by
    induction n with
    | zero => exact le_top.trans le_openSub_top
    | succ n ih =>
      change T ≤ openSub (F n ⊓ V n)
      rw [openSub_inf]
      exact le_inf ih (t n)
  have l (n i : ℕ) (r : i < n) : F n ≤ V i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with s|rfl
      · exact inf_le_left.trans (ih s)
      exact inf_le_right
  let B n := C n ⊓ F n
  refine ⟨σSup B,?_,fun i => σSup_le _ _ fun n => ?_⟩
  · have d := inf_openSub_σSup T C
    rw [inf_eq_left.mpr g] at d
    rw [d]
    apply SigmaSublocale.iSup_le
    intro n
    refine le_trans ?_ (openSub_mono (le_σSup B n))
    change _ ≤ openSub (C n ⊓ F n)
    rw [openSub_inf]
    exact le_inf inf_le_right (inf_le_left.trans (a n))
  rcases le_or_gt n i with h|h
  · exact inf_le_left.trans ((m h).trans le_sup_right)
  exact inf_le_right.trans ((l n i h).trans le_sup_left)

end SigmaSublocale
namespace SigmaSublocale
open SigmaValuation.Thinning
variable {X : Type*} [SigmaFrame X] {T : SigmaSublocale X}

/-- Some nonempty intersection of Y with a complemented element
is contained in T. The complement is taken in the ambient lattice. -/
def _root_.Order.ContainsCut {L : Type*} [Lattice L] [BoundedOrder L] (T Y : L) : Prop :=
  ∃ C : L, IsComplemented C ∧ Y ⊓ C ≤ T ∧ Y ⊓ C ≠ ⊥

/-- Preserve a clear witness in an arbitrary region while shrinking
the neighbourhood of a region that contains none of its cuts. -/
theorem shrink_preserving {G : SigmaSublocale X} (h : ¬ Order.ContainsCut T G)
    (base : ClopenGenerated X) (basis : SigmaFrame.HasCountableBasis X) {v k : X}
    (good : clearCongr (SigmaIdeal.principal v) ≤ G) (vk : v ≤ k) (t : T ≤ openSub k) :
    ∃ u, v ≤ u ∧ u ≤ k ∧ clearCongr (SigmaIdeal.principal u) ≤ G ∧ T ≤ openSub u := by
  have fit := Conditioning.fitted_of_clopens base
  let Y := G ⊓ closedSub v
  let R := clearCongr (SigmaIdeal.principal v)
  have s : R ≤ Y := le_inf good ((le_closedSub_iff_rel_bot _ _).mpr
    (R.symm ((clearCongr_rel_bot _ _).mpr (le_refl v))))
  obtain ⟨C,m,e⟩ := TailLaw.increasing_clopens base k
  have ck (i) : (C i).elt ≤ k := (le_σSup (fun j => (C j).elt) i).trans e.le
  obtain ⟨b,q⟩ := basis
  let a i := b i ⊓ (C i).compl
  have step (i) : ∃ z, T ≤ openSub z ∧
      (¬ b i ≤ k → ¬ Y ⊓ openSub (a i) ≤ openSub z) := by
    by_cases l : b i ≤ k
    · exact ⟨k,t,fun n => (n l).elim⟩
    have n : Y ⊓ openSub (a i) ≠ ⊥ := by
      intro emp
      have r := s.trans ((openSub_isCompl_closedSub _).le_right_iff.mpr (disjoint_iff.mpr emp))
      have p := (clearCongr_rel_bot (SigmaIdeal.principal v) (a i)).mp
        (R.symm ((le_closedSub_iff_rel_bot _ _).mp r))
      exact l (((C i).isCompl'.symm.le_sup_right_iff_inf_left_le.mpr p).trans
        (sup_le vk (ck i)))
    by_contra d
    refine h ⟨_,(show IsComplemented (closedSub v) from
      ⟨_,closedSub_isCompl_openSub v⟩).inf ⟨_,openSub_isCompl_closedSub (a i)⟩,?_,?_⟩
    · rw [← inf_assoc]
      exact fit T _ fun z w => Classical.byContradiction fun o => d ⟨z,w,fun _ => o⟩
    rwa [← inf_assoc]
  choose V cover keep using step
  obtain ⟨w,tw,d⟩ := diagonal_neighbourhood (fun i => (C i).elt) V (fun _ _ l => m l)
    (e.symm ▸ t) cover
  let Z := Y ⊓ closedSub w
  have principal := (show SigmaFrame.HasCountableBasis X from ⟨b,q⟩).principalIdeals
  obtain ⟨u,zero⟩ := greatest_zero principal Z
  have seen (x) : Z ≤ closedSub x ↔ x ≤ u :=
    (le_closedSub_iff_rel_bot Z x).trans
      ((Iff.intro Z.symm Z.symm).trans (zero x))
  have live : clearCongr (SigmaIdeal.principal u) ≤ Z :=
    (clear_principal_le_iff _ _).mpr fun x eq =>
      le_sup_right.trans ((zero _).mp (Z.trans ((zero u).mpr le_rfl) eq))
  refine ⟨u,(seen v).mp (inf_le_left.trans inf_le_right),?_,
    live.trans (inf_le_left.trans inf_le_left),tw.trans (openSub_mono ((seen w).mp inf_le_right))⟩
  apply q
  intro i bi
  by_contra n
  apply keep i n
  have kill := (openSub_isCompl_closedSub _).le_right_iff.mp ((seen _).mpr bi)
  have z : Y ⊓ openSub (a i) ≤ openSub w := by
    apply (openSub_isCompl_closedSub _).le_left_iff.mpr
    apply disjoint_iff.mpr
    rw [inf_right_comm]
    exact (kill.mono_right (openSub_mono inf_le_left)).eq_bot
  have l := z.trans (openSub_mono (d i))
  rw [openSub_sup] at l
  have c : Y ⊓ openSub (a i) ≤ closedSub (C i).elt := by
    apply (openSub_isCompl_closedSub _).le_right_iff.mpr
    apply disjoint_iff.mpr
    rw [inf_assoc,← openSub_inf]
    have r : a i ⊓ (C i).elt = ⊥ :=
      ((C i).isCompl'.symm.disjoint.mono_left inf_le_right).eq_bot
    rw [r,openSub_bot,inf_bot_eq]
  exact (inf_eq_left.mpr c).ge.trans
    ((closedSub_isCompl_openSub _).inf_left_le_of_le_sup_right l)

/-- A neighbourhood can be shrunk so that its removal preserves
density of every prescribed test on the new closed part. -/
theorem NoGDeltaPart.shrink (h : T.NoGDeltaPart) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) {U : ℕ → X} {v k : X}
    (good : Good U v) (vk : v ≤ k) (t : T ≤ openSub k) :
    ∃ u, v ≤ u ∧ u ≤ k ∧ Good U u ∧ T ≤ openSub u := by
  have fit := Conditioning.fitted_of_clopens base
  let G := SigmaSublocale.iInf fun i => openSub (U i)
  have g : G.IsGDelta := ⟨U,rfl⟩
  have r : ¬ Order.ContainsCut T G := by
    rintro ⟨C,c,l,n⟩
    exact n (h _ l (g.cut fit c))
  obtain ⟨u,a,b,d,w⟩ := shrink_preserving r base basis (good.clear_le U) vk t
  refine ⟨u,a,b,?_,w⟩
  exact good_of_zero U (fun i => d.trans (SigmaSublocale.iInf_le _ i))
    (fun x => clearCongr_rel_bot _ x)

end SigmaSublocale
