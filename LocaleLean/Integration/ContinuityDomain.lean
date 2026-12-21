/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularPatches

/-! # The largest open on which a second system of tests is observable

The domain of simultaneous continuity is a σ-ideal. For an equivariant
family on an ergodic system, a single nonempty patch forces continuity
on the whole domain, provided the transformation of source tests is
surjective.
-/

open Order SigmaValuation SigmaCompleteLattice LocaleLean.Integration
open SigmaSublocale
noncomputable section
namespace Observable
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ]
  {o : Y → SigmaSublocale X}
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

omit [SigmaFrame Y] in
theorem OnOpen.down {v w : X} (h : OnOpen o v) (l : w ≤ v) : OnOpen o w := by
  intro y
  obtain ⟨u,e⟩ := h y
  exact ⟨w ⊓ u,by rw [openSub_inf,e,← inf_assoc,inf_eq_left.mpr (openSub_mono l)]⟩

omit [SigmaFrame Y] in
theorem OnOpen.join {s : ℕ → X} (k : ∀ n, OnOpen o (s n)) : OnOpen o (σSup s) := by
  intro y
  choose a e using fun n => k n y
  refine ⟨σSup a,?_⟩
  rw [openSub_σSup,inf_comm,inf_openSub_σSup]
  exact congrArg SigmaSublocale.iSup (funext fun n => (e n).trans (inf_comm _ _))

def continuityIdeal (o : Y → SigmaSublocale X) : SigmaIdeal X where
  carrier := {v | OnOpen o v}
  bot_mem := fun _ => ⟨⊥,by rw [openSub_bot,bot_inf_eq]⟩
  down_closed _ _ l h := OnOpen.down h l
  σSup_mem _ h := OnOpen.join h

omit [SigmaFrame Y] in
theorem greatest_domain (pr : SigmaFrame.HasPrincipalIdeals X) (o : Y → SigmaSublocale X) :
    ∃ v : X, OnOpen o v ∧ ∀ w, OnOpen o w → w ≤ v :=
  pr (continuityIdeal o)

omit [SigmaFrame Y] in
theorem OnOpen.translate {v : X} (h : OnOpen o v) (a : X →σ X) {b : Y → Y}
    (onto : Function.Surjective b) (k : ∀ y, pullback a (o y) = o (b y)) : OnOpen o (a v) := by
  intro y
  obtain ⟨z,rfl⟩ := onto y
  obtain ⟨t,e⟩ := h z
  exact ⟨a t,by rw [← pullback_openSub,e,(coframe_pullback _).map_inf,pullback_openSub,k]⟩

theorem LocalLaws.dense_domain (h : LocalLaws o)
    (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) [IsRegularσFrame Y]
    (m : ∀ y, IsComplemented (o y)) :
    ∃ v, OnOpen o v ∧ (∀ w, OnOpen o w → w ≤ v) ∧ ∀ a, a ⊓ v = ⊥ → a = ⊥ := by
  obtain ⟨v,k,t⟩ := greatest_domain basis.principalIdeals o
  refine ⟨v,k,t,fun a d => ?_⟩
  by_contra z
  obtain ⟨w,l,n,p⟩ := h.regular_patch fit faith basis m z
  exact n (bot_unique ((le_inf l (t _ p)).trans d.le))

/-- Ergodicity in the form needed here, on the observable domain. -/
def OpenErgodic (a : X →σ X) := ∀ v, a v ≤ v → v ≠ ⊥ → v = ⊤

theorem LocalLaws.equivariant (h : LocalLaws o)
    (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) [IsRegularσFrame Y]
    (m : ∀ y, IsComplemented (o y))
    {a : X →σ X} (erg : OpenErgodic a) {b : Y → Y} (onto : Function.Surjective b)
    (k : ∀ y, pullback a (o y) = o (b y)) : ∀ y, o y ∈ Set.range openSub := by
  obtain ⟨v,l,p,d⟩ := h.dense_domain fit faith basis m
  have e : v = ⊤ := by
    by_cases n : v = ⊥
    · exact n.trans (d ⊤ (by rw [n,inf_bot_eq])).symm
    exact erg _ (p _ (l.translate a onto k)) n
  intro y
  simpa only [e,openSub_top,top_inf_eq] using l y

end Observable
end
