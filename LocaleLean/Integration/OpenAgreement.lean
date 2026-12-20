/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullAgreement

/-! # Reading off an observable logic using agreements of region laws

A region is observable iff any pair of laws agreeing on observable
nullity also agrees about its nullity. Equivalently, any two laws
agreeing on all observable prices have to agree at this region,
even if one only considers the laws taking values zero and infinity.
No basis, reference law, or fittedness is needed.
-/

open scoped ENNReal
open SigmaCompleteLattice Order SigmaValuation
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S T : Set L} {A B : L}
variable {ρ τ : SigmaValuation L}

open SigmaSublocale (openSub openSub_mono openSub_bot openSub_top)
variable {X : Type*} [SigmaFrame X] {Z : SigmaSublocale X}

theorem opens_closed (X : Type*) [SigmaFrame X] :
    CountablyClosed (Set.range (openSub (α := X))) := by
  intro s sub ct
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨⊥,by rw [sSup_empty,openSub_bot]⟩
  obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
  choose u e using fun i => sub (Set.mem_range_self (f := f) i)
  refine ⟨σSup u,?_⟩
  rw [SigmaSublocale.openSub_σSup,SigmaSublocale.iSup_eq_sSup,show openSub ∘ u = f from
    funext e]
  rfl

theorem observable_iff_null :
    (∃ u : X, openSub u = Z) ↔
    ∀ ρ τ : SigmaValuation (SigmaSublocale X),
      (∀ u, ρ (openSub u) = 0 ↔ τ (openSub u) = 0) → (ρ Z = 0 ↔ τ Z = 0) := by
  rw [← show DeterminesNull (Set.range openSub) Z ↔ ∃ u : X, openSub u = Z from
    determines_iff_mem (opens_closed X)]
  refine ⟨fun k ρ τ h => k ρ τ ?_,fun k ρ τ h => k ρ τ fun u => h _ (Set.mem_range_self _)⟩
  rintro _ ⟨u,rfl⟩
  exact h u

theorem observable_iff_binary :
    (∃ u : X, openSub u = Z) ↔
    ∀ ρ τ : SigmaValuation (SigmaSublocale X), ρ.ZeroInfinity → τ.ZeroInfinity →
      ρ.onOpens = τ.onOpens → ρ Z = τ Z := by
  constructor
  · rintro ⟨u,rfl⟩ ρ τ _ _ e
    exact DFunLike.congr_fun e u
  intro h
  apply (determines_iff_mem (opens_closed X)).mp
  apply determinesBinary_iff.mp
  intro ρ τ b c e
  apply h ρ τ b c
  exact SigmaValuation.ext fun u => e (Set.mem_range_self _)

theorem observable_iff_prices :
    (∃ u : X, openSub u = Z) ↔
    ∀ ρ τ : SigmaValuation (SigmaSublocale X), ρ.onOpens = τ.onOpens → ρ Z = τ Z := by
  refine ⟨?_,fun h => observable_iff_binary.mpr fun ρ τ _ _ => h ρ τ⟩
  rintro ⟨u,rfl⟩ ρ τ e
  exact DFunLike.congr_fun e u

theorem observable_iff_filtered :
    (∃ u : X, openSub u = Z) ↔
    ∀ ρ τ : SigmaValuation (SigmaSublocale X), ρ.IsCocontinuousOnFinite →
      τ.IsCocontinuousOnFinite → ρ.onOpens = τ.onOpens → ρ Z = τ Z :=
  ⟨fun h ρ τ _ _ => observable_iff_prices.mp h ρ τ,fun h =>
    observable_iff_binary.mpr fun ρ τ b c => h ρ τ b.cocontinuous c.cocontinuous⟩

/-- All nonobservables admit two separating extensions in a single class. -/
theorem separate_nonobservable (h : ¬ ∃ u : X, openSub u = Z) :
    ∃ τ : SigmaValuation (SigmaSublocale X), τ.ZeroInfinity ∧
      τ.onOpens = (principalTest Z).onOpens ∧ τ Z = ∞ := by
  let S := Set.range (openSub (α := X))
  refine ⟨leastTest S Z,leastTest_binary _ _,SigmaValuation.ext fun u =>
    (leastTest_agrees S Z (Set.mem_range_self u)).symm,
      ((leastTest_binary _ _) Z).resolve_left fun z => ?_⟩
  obtain ⟨U,s,c,e⟩ := leastTest_self.mp z
  exact h (e ▸ opens_closed X U s c : Z ∈ S)

end Observable
end
