/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OutsideProbability
import LocaleLean.Integration.ProbeClass
import LocaleLean.Integration.PrincipalAgreement

/-! # Recovering the greatest observable zero from one probability class

The common zeros of all probabilities with the same observable zeros
are precisely the regions below the greatest observable zero enlarged
by an intrinsically rare region. Among complemented regions there is
a greatest common zero and it is the observable itself.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice Order
noncomputable section
namespace Observable
variable {L : Type*} [Order.Coframe L] {S : Set L} {A B : L}

/-- A class of probability laws, without the names of any observations. -/
def probabilityClass (S : Set L) (ρ : SigmaValuation L) :=
  {τ : SigmaValuation L | τ.IsProbabilityValuation ∧ NullAgreement S ρ τ}

def commonZero (K : Set (SigmaValuation L)) (A : L) :=
  ∀ τ ∈ K, τ A = 0

def commonPart (K : Set (SigmaValuation L)) :=
  sSup {C | IsComplemented C ∧ commonZero K C}

def zeroOpen (S : Set L) (ρ : SigmaValuation L) := sSup (S ∩ ρ.zeros)

theorem probabilityClass_eq {ρ : SigmaValuation L} {T : Set L}
    (e : nullClass S ρ = nullClass T ρ) : probabilityClass S ρ = probabilityClass T ρ :=
  Set.ext fun τ => and_congr_right fun _ => Set.ext_iff.mp e τ

namespace KernelFamily
open LocaleLean.Integration.Conditioning
variable {X : Type*} [SigmaFrame X]
  {S : Set (SigmaSublocale X)} {A B : SigmaSublocale X}
  (μ : SigmaValuation X) [μ.IsFiniteValuation]
  (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful μ) (h : KernelFamily S)
  (ρ : SigmaValuation (SigmaSublocale X))
include fit faith h

theorem greatest_zero : IsGreatest (S ∩ ρ.zeros) (zeroOpen S ρ) := by
  let := h.logic
  have f := h.strict μ fit (OrderIso.refl _) faith
  obtain ⟨u,k,l⟩ := greatest_of_σSup f (fun a : S => ρ a.val = 0)
    ⟨⟨⊥,h.bot⟩,ρ.map_bot⟩ (fun g m =>
      ρ.zeros_closed (Set.range fun i => (g i).val) (Set.range_subset_iff.mpr m)
        (Set.countable_range _))
  have t : IsGreatest (S ∩ ρ.zeros) u.val :=
    ⟨⟨u.property,k⟩,fun a e => l ⟨a,e.1⟩ e.2⟩
  have e : zeroOpen S ρ = u.val := le_antisymm (sSup_le t.2) (le_sSup t.1)
  rw [e]
  exact t

theorem zero_open_mem : zeroOpen S ρ ∈ S := (h.greatest_zero μ fit faith ρ).1.1

theorem zero_on_iff (m : A ∈ S) : ρ A = 0 ↔ A ≤ zeroOpen S ρ :=
  ⟨fun z => (h.greatest_zero μ fit faith ρ).2 ⟨m,z⟩,
    fun l => ρ.zeros_lower l (h.greatest_zero μ fit faith ρ).1.2⟩

theorem zeroOpen_off (A : SigmaSublocale X) :
    zeroOpen S (μ.offRegion fit A) = innerJoin S A := by
  unfold zeroOpen innerJoin
  apply congrArg sSup
  exact Set.ext fun C => and_congr_right fun m =>
    μ.offRegion_complemented fit faith (h.complemented C m)

theorem inner_mem (A : SigmaSublocale X) : innerJoin S A ∈ S := by
  rw [← h.zeroOpen_off μ fit faith]
  exact h.zero_open_mem μ fit faith _

theorem representative :
    NullAgreement S ρ (μ.offRegion fit (zeroOpen S ρ)) := by
  intro a m
  rw [h.zero_on_iff μ fit faith ρ m,μ.offRegion_complemented fit faith (h.complemented a m)]

theorem common_zero_iff :
    commonZero (probabilityClass S ρ) A ↔
    ∃ N, IsRare N ∧ A ≤ zeroOpen S ρ ⊔ N := by
  have m := h.zero_open_mem μ fit faith ρ
  constructor
  · intro k
    by_cases t : zeroOpen S ρ = ⊤
    · exact ⟨⊥,(Random.null_iff_rare μ fit faith _).mp μ.outerSub_bot,
        by rw [t,top_sup_eq]; exact le_top⟩
    have z := k _ ⟨μ.offRegion_probability fit faith t,h.representative μ fit faith ρ⟩
    obtain ⟨C,c⟩ := h.complemented _ m
    rw [offRegion,SigmaValuation.normalize_zero,abovePrice_cut _ c,cut_apply] at z
    refine ⟨_,(Random.null_iff_rare μ fit faith _).mp (show μ.outerSub (A ⊓ C) = 0 from z),?_⟩
    rw [sup_inf_left,c.sup_eq_top,inf_top_eq]
    exact le_sup_right
  rintro ⟨N,n,l⟩ τ ⟨t,d⟩
  have z := (d _ m).mp ((h.zero_on_iff μ fit faith ρ m).mpr le_rfl)
  have q := zero_of_finite_charge μ fit faith ((Random.null_iff_rare μ fit faith N).mpr n)
    τ (τ.measure_ne_top _)
  exact bot_unique ((τ.mono l).trans ((τ.map_sup _ _).trans (by rw [z,q,zero_add]; exact le_rfl)))

theorem common_complemented (a : IsComplemented A) :
    commonZero (probabilityClass S ρ) A ↔ A ≤ zeroOpen S ρ := by
  constructor
  · intro k
    by_cases t : zeroOpen S ρ = ⊤
    · rw [t]; exact le_top
    exact (μ.offRegion_complemented fit faith a).mp
      (k _ ⟨μ.offRegion_probability fit faith t,h.representative μ fit faith ρ⟩)
  intro l τ r
  have m := h.zero_open_mem μ fit faith ρ
  exact τ.zeros_lower l ((r.2 _ m).mp ((h.zero_on_iff μ fit faith ρ m).mpr le_rfl))

theorem commonPart_eq : commonPart (probabilityClass S ρ) = zeroOpen S ρ := by
  refine le_antisymm (sSup_le fun _ m => (h.common_complemented μ fit faith ρ m.1).mp m.2) ?_
  have c := h.complemented _ (h.zero_open_mem μ fit faith ρ)
  exact le_sSup (show IsComplemented (zeroOpen S ρ) ∧ _ from
    ⟨c,(h.common_complemented μ fit faith ρ c).mpr le_rfl⟩)

end KernelFamily

end Observable
end
