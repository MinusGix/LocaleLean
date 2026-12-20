/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanProjection

/-! # The greatest dominated law carried by a region

Project a finite law onto each constructible superset, then take the
filtered infimum. This yields an additive projection for every region,
with a universal property and no fittedness requirement.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale.Constructible (above)
variable {A B : SigmaSublocale X} {μ ν : FiniteLaw X}

private def stage (μ : FiniteLaw X) (A : SigmaSublocale X) (c : above A) :=
  (Split.choose c.property.1).keep μ

theorem above_directed (A : SigmaSublocale X) :
    Directed (· ≥ ·) (fun c : above A => c.val) := by
  intro i j
  obtain ⟨k,m,l,r⟩ := SigmaSublocale.Constructible.directed A i.val i.property j.val j.property
  exact ⟨⟨k,m⟩,l,r⟩

theorem above_meet (A : SigmaSublocale X) : (⨅ c : above A, c.val) = A :=
  (sInf_eq_iInf' _).symm.trans (SigmaSublocale.Constructible.meet A)

private theorem stages (μ : FiniteLaw X) (A : SigmaSublocale X) :
    Directed (· ≥ ·) (stage μ A) := by
  intro i j
  obtain ⟨k,l,r⟩ := above_directed A i j
  exact ⟨k,(Split.choose k.property.1).compare _ l μ,(Split.choose k.property.1).compare _ r μ⟩

local instance (A : SigmaSublocale X) : Nonempty (above A) :=
  (SigmaSublocale.Constructible.nonempty A).to_subtype

/-- Greatest sublaw of μ factoring through A. -/
def part (μ : FiniteLaw X) (A : SigmaSublocale X) : FiniteLaw X :=
  filtered (stage μ A) (stages μ A)

theorem part_le (μ : FiniteLaw X) (A : SigmaSublocale X) : μ.part A ≤ μ := by
  let i := Classical.arbitrary (above A)
  exact (filtered_le (stages μ A) i).trans ((Split.choose i.property.1).le _)

theorem part_carrier (μ : FiniteLaw X) (A : SigmaSublocale X) : (μ.part A).carrier ≤ A := by
  refine le_trans ?_ (above_meet A).le
  exact le_iInf fun i => (carrier_mono (filtered_le (stages μ A) i)).trans
    ((Split.choose i.property.1).left _)

theorem le_part : ν ≤ μ.part A ↔ ν ≤ μ ∧ ν.carrier ≤ A :=
  ⟨fun h => ⟨h.trans (part_le _ _),(carrier_mono h).trans (part_carrier _ _)⟩,
    fun ⟨l,e⟩ => le_filtered (stages μ A) fun i =>
      (Split.choose i.property.1).greatest l (e.trans i.property.2)⟩

theorem part_mono (μ : FiniteLaw X) (l : A ≤ B) : μ.part A ≤ μ.part B :=
  le_part.mpr ⟨part_le _ _,(part_carrier _ _).trans l⟩

theorem part_mono_law (l : μ ≤ ν) (A : SigmaSublocale X) : μ.part A ≤ ν.part A :=
  le_part.mpr ⟨(part_le _ _).trans l,part_carrier _ _⟩

theorem part_eq_iff : μ.part A = μ ↔ μ.carrier ≤ A :=
  ⟨fun eq => (congrArg carrier eq).ge.trans (part_carrier _ _),
    fun l => le_antisymm (part_le _ _) (le_part.mpr ⟨le_rfl,l⟩)⟩

@[simp] theorem part_top (μ : FiniteLaw X) : μ.part ⊤ = μ := part_eq_iff.mpr le_top

@[simp] theorem part_bot (μ : FiniteLaw X) : μ.part ⊥ = 0 :=
  eq_zero_of_carrier (bot_unique (part_carrier _ _))

theorem part_part (μ : FiniteLaw X) (A B : SigmaSublocale X) :
    (μ.part A).part B = μ.part (A ⊓ B) := by
  apply le_antisymm
  · rw [le_part,le_inf_iff,← and_assoc,← le_part]
    exact ⟨part_le _ _,part_carrier _ _⟩
  rw [le_part]
  exact ⟨part_mono _ inf_le_left,(part_carrier _ _).trans inf_le_right⟩

theorem part_split (μ : FiniteLaw X) (s : Split A B) : μ.part A = s.keep μ :=
  le_antisymm (s.greatest (part_le _ _) (part_carrier _ _)) (le_part.mpr ⟨s.le _,s.left _⟩)

@[simp] theorem part_open (μ : FiniteLaw X) (u v : X) :
    μ.part (openSub u) v = μ (u ⊓ v) := by rw [part_split μ (Split.basic u)]; rfl

@[simp] theorem part_closed (μ : FiniteLaw X) (u v : X) :
    μ.part (closedSub u) v = μ (u ⊔ v) - μ u := by
  rw [part_split μ (Split.basic u).swap]
  rfl

theorem part_add (μ ν : FiniteLaw X) (A : SigmaSublocale X) :
    (μ + ν).part A = μ.part A + ν.part A := by
  apply ext
  intro x
  change (⨅ i, stage (μ + ν) A i x) = (⨅ i, stage μ A i x) + (⨅ i, stage ν A i x)
  rw [ENNReal.iInf_add_iInf]
  · exact iInf_congr fun i => congrArg (fun p : FiniteLaw X => p x)
      ((Split.choose i.property.1).add μ ν)
  intro i j
  obtain ⟨k,l,r⟩ := above_directed A i j
  exact ⟨k,add_le_add (eval_le ((Split.choose k.property.1).compare
    (Split.choose i.property.1) l μ) x) (eval_le ((Split.choose k.property.1).compare
    (Split.choose j.property.1) r ν) x)⟩


section Continuity

variable {ι : Type*} [Nonempty ι] {f : ι → SigmaSublocale X}

omit [Nonempty ι] in
theorem directed_part (μ : FiniteLaw X) (d : Directed (· ≥ ·) f) :
    Directed (· ≥ ·) (fun i => μ.part (f i)) := by
  intro i j
  obtain ⟨k,l,r⟩ := d i j
  exact ⟨k,μ.part_mono l,μ.part_mono r⟩

theorem part_iInf (μ : FiniteLaw X) (d : Directed (· ≥ ·) f) :
    μ.part (⨅ i, f i) = filtered _ (μ.directed_part d) := by
  refine le_antisymm (le_filtered _ fun i => μ.part_mono (iInf_le _ i)) ?_
  apply le_part.mpr
  exact ⟨(filtered_le _ (Classical.arbitrary ι)).trans (part_le _ _),
    le_iInf fun i => (carrier_mono (filtered_le _ i)).trans (part_carrier _ _)⟩

theorem part_iInf_apply (μ : FiniteLaw X) (d : Directed (· ≥ ·) f) (u : X) :
    μ.part (⨅ i, f i) u = ⨅ i, μ.part (f i) u := by rw [part_iInf μ d,filtered_apply]

end Continuity

/-- Finite Boolean neighborhoods compute the restriction, also when
the given region is not a countable meet of Boolean tests. -/
theorem part_envelope (μ : FiniteLaw X) (A : SigmaSublocale X) (u : X) :
    μ.part A u = ⨅ C ∈ above A, μ.part C u := by
  rw [iInf_subtype',← part_iInf_apply μ (above_directed A),above_meet]

theorem part_inter_carrier (μ : FiniteLaw X) (l : μ.carrier ≤ A) (B : SigmaSublocale X) :
    μ.part (A ⊓ B) = μ.part B := by rw [← part_part,part_eq_iff.mpr l]

theorem part_split_sup (μ : FiniteLaw X) {C} (s : Split A C) (B : SigmaSublocale X) :
    μ.part (A ⊔ B) = s.keep μ + (s.drop μ).part B := by
  have keep := part_eq_iff.mpr ((s.left μ).trans (le_sup_left : A ≤ A ⊔ B))
  have drop := part_inter_carrier _ (s.right μ) (A ⊔ B)
  rw [inf_sup_left,s.pair.symm.inf_eq_bot,bot_sup_eq,
    part_inter_carrier _ (s.right μ)] at drop
  conv_lhs => rw [← s.total μ,part_add,keep,← drop]

theorem part_modular_left (μ : FiniteLaw X) {C} (s : Split A C) (B : SigmaSublocale X) :
    μ.part A + μ.part B = μ.part (A ⊓ B) + μ.part (A ⊔ B) := by
  rw [part_split_sup μ s,← part_part,part_split μ s]
  have t : μ.part B = (s.keep μ).part B + (s.drop μ).part B := by
    rw [← part_add,s.total]
  rw [t]
  ac_rfl

/-- Modularity in the region argument, with values in finite laws. -/
theorem part_modular (μ : FiniteLaw X) (A B : SigmaSublocale X) :
    μ.part A + μ.part B = μ.part (A ⊓ B) + μ.part (A ⊔ B) := by
  have d : Directed (· ≥ ·) (fun c : above A => c.val ⊓ B) := by
    intro i j
    obtain ⟨k,l,r⟩ := above_directed A i j
    exact ⟨k,inf_le_inf_right _ l,inf_le_inf_right _ r⟩
  have e : Directed (· ≥ ·) (fun c : above A => c.val ⊔ B) := by
    intro i j
    obtain ⟨k,l,r⟩ := above_directed A i j
    exact ⟨k,sup_le_sup_right l _,sup_le_sup_right r _⟩
  apply ext
  intro x
  have step (i : above A) :
      μ.part i.val x + μ.part B x = μ.part (i.val ⊓ B) x + μ.part (i.val ⊔ B) x :=
    congrArg (fun p : FiniteLaw X => p x) (μ.part_modular_left (Split.choose i.property.1) B)
  rw [add_apply,add_apply,← above_meet A,iInf_inf,iInf_sup_eq,
    μ.part_iInf_apply (above_directed A),μ.part_iInf_apply d,μ.part_iInf_apply e,
    ENNReal.iInf_add,ENNReal.iInf_add_iInf]
  · exact iInf_congr step
  intro i j
  obtain ⟨k,l,r⟩ := above_directed A i j
  exact ⟨k,add_le_add (eval_le (μ.part_mono (inf_le_inf_right _ l)) x)
    (eval_le (μ.part_mono (sup_le_sup_right r _)) x)⟩

end SigmaValuation.FiniteLaw
end
