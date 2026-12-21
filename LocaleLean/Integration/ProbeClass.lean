/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullAgreement
import LocaleLean.Integration.AllLogics

/-! # Questions about one given price on the region lattice

For a given law return all laws agreeing with it on observations.
One may instead return all laws agreeing about zero observations.
Either experiment, applied to the principal tests of complemented
regions, recovers the observable family.
-/

open scoped ENNReal
open SigmaCompleteLattice Order SigmaValuation
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S T : Set L} {A B : L}
variable {ρ τ : SigmaValuation L}

/-- The whole class of laws agreeing with a given law on observables. -/
def priceClass (S : Set L) (ρ : SigmaValuation L) :=
  {τ : SigmaValuation L | Set.EqOn ρ τ S}

/-- The corresponding class when the only observed prices are zero tests. -/
def nullClass (S : Set L) (ρ : SigmaValuation L) :=
  {τ : SigmaValuation L | NullAgreement S ρ τ}

def binaryPart (ρ : SigmaValuation L) := ofZeros ρ.zeros_lower ρ.zeros_closed

theorem binary_class : τ ∈ nullClass S ρ ↔ binaryPart τ ∈ priceClass S (binaryPart ρ) := by
  change NullAgreement S ρ τ ↔ Set.EqOn (ofZeros _ _) (ofZeros _ _) S
  rw [← agrees_binary (ofZeros_binary _ _) (ofZeros_binary _ _)]
  simp only [NullAgreement,ofZeros_iff,zeros,Set.mem_ofPred_eq]

theorem nullClass_of_binary (e : priceClass S (binaryPart ρ) = priceClass T (binaryPart ρ)) :
    nullClass S ρ = nullClass T ρ := by
  ext τ
  rw [binary_class,binary_class,e]

theorem KernelFamily.closed (h : KernelFamily S) : CountablyClosed S := by
  intro U sub c
  rcases U.eq_empty_or_nonempty with rfl|ne
  · rw [sSup_empty]
    exact h.bot
  obtain ⟨f,rfl⟩ := c.exists_eq_range ne
  exact h.join _ fun i => sub (Set.mem_range_self (f := f) i)

/-- For a principal test, does every binary law in its class also vanish at A? -/
theorem observed_from_priceClass (h : CountablyClosed S) :
    A ∈ S ↔ ∀ τ ∈ priceClass S (principalTest A), τ.ZeroInfinity → τ A = 0 := by
  refine ⟨fun m τ e _ => (e m).symm.trans (principalTest_zero.mpr le_rfl),fun d => ?_⟩
  obtain ⟨U,s,c,rfl⟩ := leastTest_self.mp
    (d _ (leastTest_agrees S A) (leastTest_binary _ _))
  exact h U s c

theorem observed_from_nullClass (h : CountablyClosed S) :
    A ∈ S ↔ ∀ τ ∈ nullClass S (principalTest A), τ.ZeroInfinity → τ A = 0 := by
  refine ⟨fun m τ e _ => (e A m).mp (principalTest_zero.mpr le_rfl),fun d =>
    (observed_from_priceClass h).mpr fun τ e k => ?_⟩
  exact d τ ((agrees_binary (principalTest_binary _) k).mpr e) k

/-- Queries sufficient to distinguish all the candidate logics in L. -/
def Distinguishes {ι : Type*} (p : ι → SigmaValuation L) :=
  ∀ S T : Set L, KernelFamily S → KernelFamily T →
    (∀ i, priceClass S (p i) = priceClass T (p i)) → S = T

def DistinguishesNulls {ι : Type*} (p : ι → SigmaValuation L) :=
  ∀ S T : Set L, KernelFamily S → KernelFamily T →
    (∀ i, nullClass S (p i) = nullClass T (p i)) → S = T

abbrev Complemented (L : Type*) [Order.Coframe L] := {a : L // IsComplemented a}

def questions (A : Complemented L) := principalTest A.val

theorem questions_suffice (L : Type*) [Order.Coframe L] :
    Distinguishes (questions (L := L)) := by
  intro S T h g e
  ext A
  by_cases c : IsComplemented A
  · rw [observed_from_priceClass h.closed,observed_from_priceClass g.closed]
    exact Iff.of_eq (congrArg (fun U => ∀ τ ∈ U, τ.ZeroInfinity → τ A = 0) (e ⟨A,c⟩))
  exact iff_of_false (mt (h.complemented A) c) (mt (g.complemented A) c)

theorem null_questions_suffice (L : Type*) [Order.Coframe L] :
    DistinguishesNulls (questions (L := L)) := by
  intro S T h g e
  ext A
  by_cases c : IsComplemented A
  · rw [observed_from_nullClass h.closed,observed_from_nullClass g.closed]
    exact Iff.of_eq (congrArg (fun U => ∀ τ ∈ U, τ.ZeroInfinity → τ A = 0) (e ⟨A,c⟩))
  exact iff_of_false (mt (h.complemented A) c) (mt (g.complemented A) c)

end Observable
end
