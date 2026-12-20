/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OpenAgreement

/-! # When is it enough to compare principal tests?

For arbitrary observations, principal tests recover the closure under
arbitrary joins. For opens of any σ-frame with principal σ-ideals
this is precisely the observable logic. The least element of the
agreement class of a region gives its interior.
-/

open scoped ENNReal
open SigmaCompleteLattice Order SigmaValuation
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S T : Set L} {A B : L}
variable {ρ τ : SigmaValuation L}

/-- A relation on the elements of the reconstructed lattice alone. -/
def PrincipalAgreement (S : Set L) (A B : L) :=
  Set.EqOn (principalTest A) (principalTest B) S

theorem principal_iff :
    PrincipalAgreement S A B ↔ ∀ x ∈ S, x ≤ A ↔ x ≤ B := by
  unfold PrincipalAgreement
  rw [← agrees_binary (principalTest_binary _) (principalTest_binary _)]
  simp only [NullAgreement,principalTest_zero]

/-- A join in the ambient lattice. Membership in S is a further property. -/
def innerJoin (S : Set L) (A : L) := sSup (S ∩ Set.Iic A)

theorem innerJoin_le (S : Set L) (A : L) : innerJoin S A ≤ A :=
  sSup_le fun _ m => m.2

theorem le_innerJoin (m : B ∈ S) : B ≤ innerJoin S A ↔ B ≤ A :=
  ⟨fun l => l.trans (innerJoin_le _ _),fun l => le_sSup (show B ∈ S ∩ Set.Iic A from ⟨m,l⟩)⟩

theorem least_principal (S : Set L) (A : L) :
    IsLeast {B | PrincipalAgreement S A B} (innerJoin S A) :=
  ⟨principal_iff.mpr fun _ m => (le_innerJoin m).symm,fun _ e =>
    sSup_le fun _ m => (principal_iff.mp e _ m.1).mp m.2⟩

theorem principal_iff_join :
    PrincipalAgreement S A B ↔ innerJoin S A = innerJoin S B := by
  rw [principal_iff]
  refine ⟨fun h => congrArg sSup (Set.ext fun x =>
    and_congr_right fun m => h x m),fun e x m => ?_⟩
  rw [← le_innerJoin m,← le_innerJoin (A := B) m,e]

theorem recovered_principal :
    (∀ B, PrincipalAgreement S A B → A ≤ B) ↔ ∃ U ⊆ S, sSup U = A := by
  refine ⟨fun h => ⟨_,Set.inter_subset_left,le_antisymm (innerJoin_le S A)
    (h _ (least_principal S A).1)⟩,?_⟩
  rintro ⟨U,s,rfl⟩ B e
  exact sSup_le fun _ m => (principal_iff.mp e _ (s m)).mp (le_sSup m)

theorem principal_finer :
    (∀ A B, PrincipalAgreement S A B → PrincipalAgreement T A B) ↔
      ∀ x ∈ T, ∃ U ⊆ S, sSup U = x := by
  refine ⟨fun h x m => recovered_principal.mp fun B e =>
    (principal_iff.mp (h x B e) x m).mp le_rfl,fun h A B e => principal_iff.mpr ?_⟩
  intro x m
  obtain ⟨U,s,rfl⟩ := h x m
  exact ⟨fun l => sSup_le fun _ k => (principal_iff.mp e _ (s k)).mp ((le_sSup k).trans l),
    fun l => sSup_le fun _ k => (principal_iff.mp e _ (s k)).mpr ((le_sSup k).trans l)⟩

open SigmaSublocale (openSub openSub_bot openSub_mono)
variable {X : Type*} [SigmaFrame X] {Z : SigmaSublocale X}

def insideIdeal (Z : SigmaSublocale X) : SigmaIdeal X where
  carrier := {u | openSub u ≤ Z}
  bot_mem := by simp only [Set.mem_ofPred_eq,openSub_bot,bot_le]
  down_closed _ _ l h := (openSub_mono l).trans h
  σSup_mem f m := by
    change openSub (σSup f) ≤ Z
    rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    exact sSup_le (by rintro _ ⟨i,rfl⟩; exact m i)

variable (pr : SigmaFrame.HasPrincipalIdeals X)
include pr

theorem innerJoin_observable (Z : SigmaSublocale X) :
    ∃ u, openSub u = innerJoin (Set.range openSub) Z := by
  obtain ⟨u,m,h⟩ := pr (insideIdeal Z)
  refine ⟨u,le_antisymm ((le_innerJoin (Set.mem_range_self u)).mpr m) ?_⟩
  apply sSup_le
  rintro _ ⟨⟨x,rfl⟩,l⟩
  exact openSub_mono (h x l)

theorem observable_iff_principal :
    (∃ u : X, openSub u = Z) ↔
    ∀ B, PrincipalAgreement (Set.range openSub) Z B → Z ≤ B := by
  constructor
  · rintro ⟨u,rfl⟩ B e
    exact (principal_iff.mp e _ (Set.mem_range_self u)).mp le_rfl
  intro h
  obtain ⟨u,e⟩ := innerJoin_observable pr Z
  exact ⟨u,e.trans (le_antisymm (innerJoin_le _ _) (h _ (least_principal _ _).1))⟩

theorem observable_iff_principal_laws :
    (∃ u : X, openSub u = Z) ↔
    ∀ B, (principalTest Z).onOpens = (principalTest B).onOpens → Z ≤ B := by
  rw [observable_iff_principal pr]
  refine ⟨fun h B e => h B ?_,fun h B e => h B
    (SigmaValuation.ext fun u => e (Set.mem_range_self u))⟩
  rintro _ ⟨u,rfl⟩
  exact DFunLike.congr_fun e u

end Observable
end
