/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BinaryPrices

/-! # Observations recovered from the relation of agreement on zeros

For an arbitrary family S the zero tests forced by agreement on S
are precisely its countable joins. The two separating laws can be
taken zero-infinity, one of them principal. Agreement on principal
tests alone detects arbitrary joins.
-/

open scoped ENNReal
open SigmaCompleteLattice Order SigmaValuation
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S T : Set L} {A B : L}
variable {ρ τ : SigmaValuation L}

/-- No labels of observables or numerical prices are recorded by this relation. -/
def NullAgreement (S : Set L) (ρ τ : SigmaValuation L) :=
  ∀ x ∈ S, ρ x = 0 ↔ τ x = 0

def DeterminesNull (S : Set L) (A : L) :=
  ∀ ρ τ : SigmaValuation L, NullAgreement S ρ τ → (ρ A = 0 ↔ τ A = 0)

def DeterminesBinary (S : Set L) (A : L) :=
  ∀ ρ τ : SigmaValuation L, ρ.ZeroInfinity → τ.ZeroInfinity →
    Set.EqOn ρ τ S → ρ A = τ A

theorem agrees_binary (h : ρ.ZeroInfinity) (g : τ.ZeroInfinity) :
    NullAgreement S ρ τ ↔ Set.EqOn ρ τ S :=
  ⟨fun k _ m => (h.eq_iff _ _ g).mpr (k _ m),fun k _ m => (h.eq_iff _ _ g).mp (k m)⟩

/-- The smallest possible zero family if the observations below A have price zero. -/
def leastTest (S : Set L) (A : L) :=
  ofZeros (countableHull_lower (S ∩ Set.Iic A)) (countableHull_closed _)

theorem leastTest_binary (S : Set L) (A : L) : (leastTest S A).ZeroInfinity :=
  ofZeros_binary _ _

theorem leastTest_zero : leastTest S A B = 0 ↔ B ∈ countableHull (S ∩ Set.Iic A) :=
  ofZeros_iff _ _

theorem leastTest_agrees (S : Set L) (A : L) :
    Set.EqOn (principalTest A) (leastTest S A) S := by
  rw [← agrees_binary (principalTest_binary _) (leastTest_binary _ _)]
  intro x m
  rw [principalTest_zero,leastTest_zero]
  refine ⟨fun h => subset_countableHull _ ⟨m,h⟩,?_⟩
  rintro ⟨U,sub,_,l⟩
  exact l.trans (sSup_le fun _ k => (sub k).2)

theorem leastTest_self :
    leastTest S A A = 0 ↔ ∃ U ⊆ S, U.Countable ∧ sSup U = A := by
  rw [leastTest_zero]
  constructor
  · rintro ⟨U,s,c,l⟩
    exact ⟨U,fun _ m => (s m).1,c,le_antisymm (sSup_le fun _ m => (s m).2) l⟩
  rintro ⟨U,s,c,rfl⟩
  exact ⟨U,fun _ m => ⟨s m,le_sSup m⟩,c,le_rfl⟩

theorem DeterminesNull.binary (h : DeterminesNull S A) : DeterminesBinary S A :=
  fun ρ τ b c e => (b.eq_iff _ _ c).mpr (h ρ τ ((agrees_binary b c).mpr e))

theorem DeterminesBinary.join (h : DeterminesBinary S A) :
    ∃ U ⊆ S, U.Countable ∧ sSup U = A := by
  apply leastTest_self.mp
  rw [← h _ _ (principalTest_binary _) (leastTest_binary _ _) (leastTest_agrees S A)]
  exact principalTest_zero.mpr le_rfl

theorem determines_join (s : T ⊆ S) (c : T.Countable) : DeterminesNull S (sSup T) := by
  intro ρ τ h
  exact ⟨fun z => τ.zeros_closed T
    (fun _ m => (h _ (s m)).mp (ρ.zeros_lower (le_sSup m) z)) c,
    fun z => ρ.zeros_closed T
    (fun _ m => (h _ (s m)).mpr (τ.zeros_lower (le_sSup m) z)) c⟩

theorem determinesNull_iff : DeterminesNull S A ↔ ∃ U ⊆ S, U.Countable ∧ sSup U = A := by
  refine ⟨fun h => h.binary.join,?_⟩
  rintro ⟨U,s,c,rfl⟩
  exact determines_join s c

theorem determinesBinary_iff : DeterminesBinary S A ↔ DeterminesNull S A :=
  ⟨fun h => determinesNull_iff.mpr h.join,DeterminesNull.binary⟩

theorem determines_iff_mem (h : CountablyClosed S) : DeterminesNull S A ↔ A ∈ S := by
  refine ⟨fun d => ?_,fun m _ _ a => a A m⟩
  obtain ⟨U,s,c,rfl⟩ := d.binary.join
  exact h U s c

/-- The relation also recovers the inclusion order of observation families. -/
theorem finer_iff (h : CountablyClosed S) :
    (∀ ρ τ, NullAgreement S ρ τ → NullAgreement T ρ τ) ↔ T ⊆ S :=
  ⟨fun k _ m => (determines_iff_mem h).mp fun ρ τ a => k ρ τ a _ m,
    fun s _ _ a _ m => a _ (s m)⟩

theorem same_iff (h : CountablyClosed S) (g : CountablyClosed T) :
    NullAgreement S = NullAgreement T ↔ S = T := by
  refine ⟨fun e => Set.Subset.antisymm ((finer_iff g).mp ?_) ((finer_iff h).mp ?_),
    fun e => e ▸ rfl⟩ <;> rw [e] <;> exact fun _ _ => id

end Observable
end
