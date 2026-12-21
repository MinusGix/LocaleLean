/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CategoryTests
import LocaleLean.Integration.TwoInvariant

/-! # Invariant regular presentations below the category covering number

For these weights a bijective open-ergodic action still determines
the entire observable logic. Both presentations in the comparison
can have a basis strictly larger than countable, when the cardinal
inequality allows it.
-/

open Cardinal
open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ] {F : SigmaSublocale Y → SigmaSublocale X}
  {a : X →σ X} {b : Y →σ Y}

variable {ι κ : Type} {w : ι → X} {v : κ → Y}

theorem opens_invariant (k : Function.Bijective b) (m : ClopenGenerated Y) :
    Set.range openSub ⊆ InvariantOpens (pullback b) := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨c,rfl⟩ := m y
  refine ⟨fun i => openSub (c i).elt,fun i =>
    ⟨_,observedAlgebra,observed_predecessors k,⟨c i,rfl⟩⟩,?_⟩
  rw [openSub_σSup,iSup_eq_sSup]
  rfl

variable (fit : IsFitted X) (faith : Random.IsFaithful μ)
  (size : #ι < CategoryCover.number) (base : SigmaFrame.IsSigmaBasis w)
  (ka : Function.Bijective a) (erg : Observable.OpenErgodic a)
include fit faith size base ka erg

theorem category_clopens : InvariantTests (pullback a) = observedClopens X :=
  clopens_of_observable ka fun _ t => t.observable_below_cover size base fit faith erg

theorem category_opens [IsRegularσFrame X] :
    InvariantOpens (pullback a) = Set.range openSub :=
  opens_of_clopens (category_clopens fit faith size base ka erg) faith.clopen_generated

theorem category_conjugacy [IsRegularσFrame X] [IsRegularσFrame Y]
    (s : #κ < CategoryCover.number) (d : SigmaFrame.IsSigmaBasis v)
    (kb : Function.Bijective b) (e : SigmaSublocale Y ≃o L)
    (k : ∀ Z, pullback a (e Z) = e (pullback b Z)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  have ny := SigmaValuation.along_strict fit faith e
  have fy := Conditioning.fitted_of_clopens ny.clopen_generated
  have j (D) : e D ∈ Set.range openSub ↔ D ∈ InvariantOpens (pullback b) := by
    rw [← category_opens fit faith size base ka erg,invariant_opens_iff e k]
  have eb : Observable.OpenErgodic b := by
    intro y l n
    obtain ⟨x,r⟩ := (j (openSub y)).mpr (opens_invariant kb ny.clopen_generated
      (Set.mem_range_self _))
    have m : a x ≤ x := by
      rw [← openSub_le_openSub_iff,← pullback_openSub,r,k,pullback_openSub]
      exact e.monotone (openSub_mono l)
    have q := erg x m (fun z => n (openSub_injective (e.injective
      (r.symm.trans (by simp only [z,openSub_bot,e.map_bot])))))
    exact openSub_injective (e.injective (r.symm.trans (by simp only [q,openSub_top,e.map_top])))
  ext Z
  obtain ⟨D,rfl⟩ := e.surjective Z
  rw [j,category_opens fy ny s d kb eb]
  exact ⟨fun ⟨u,m⟩ => ⟨u,e.injective m⟩,fun ⟨u,m⟩ => ⟨u,congrArg e m⟩⟩

theorem category_presentation [IsRegularσFrame X] [IsRegularσFrame Y]
    (s : #κ < CategoryCover.number) (d : SigmaFrame.IsSigmaBasis v)
    (e : SigmaSublocale Y ≃o L)
    (k : pullback a '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  obtain ⟨b,kb,r⟩ := conjugation e (bijective_pullback ka).injective k
  exact category_conjugacy fit faith size base ka erg s d kb e r

end SigmaSublocale
end

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)
local notation "W" => ExactCompletion Exact

theorem unique_below_cover {Y : Type*} [SigmaFrame Y] [IsRegularσFrame Y]
    {ι : Type} {w : ι → Y} (size : #ι < CategoryCover.number) (base : SigmaFrame.IsSigmaBasis w)
    {z : ℤ} (nz : z ≠ 0) (e : SigmaSublocale Y ≃o L)
    (k : shift z '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  let := ClopenGenerated.regular random_clopen_cover
  obtain ⟨v,d⟩ := random_basis
  have bx := SigmaFrame.IsSigmaBasis.of_principal random_basis.principalIdeals d
  exact category_presentation random_fitted randomValuation_faithful
    (by simpa using CategoryCover.uncountable) bx (perm_bijective _) (shift_ergodic nz)
    size base e k

end Coordinates
end CantorSpace.NullPieces
end
