/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableCarriers

/-! # Null reconstruction from a σ-finite law on regions

The cover need only consist of finite-price regions. Neither an open
exhaustion nor stable σ-continuity is required. Restricting any law
on regions to open observations within one finite patch gives a
finite law on opens. Complemented cuts distribute over the cover,
which is the only place continuity for such cuts is needed.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

open Order Order.BoundedJoinIdeal
open SigmaSublocale (rel_iff_restrictions comapOrderIso)

variable (ρ : SigmaValuation (SigmaSublocale X))

/-- The part left after deleting every complemented zero region. -/
def zeroCore : SigmaSublocale X :=
  sInf {v | ∃ k, IsCompl v k ∧ k ∈ ρ.zeros}

theorem zeroCore_selects : OutsideCovered ρ.zeros ρ.zeroCore :=
  fun _ _ h => le_sInf (by rintro _ ⟨k,c,z⟩; exact h _ k c z)

theorem zeroCore_le {Z D : SigmaSublocale X} (c : IsCompl Z D) (z : ρ D = 0) :
    ρ.zeroCore ≤ Z := sInf_le ⟨D,c,z⟩

section Cover
variable {u : ℕ → SigmaSublocale X} (full : σSup u = ⊤) (fin : ∀ i, ρ (u i) ≠ ∞)

/-- These open prices on a patch make sense even when cutting the
whole region law by that same patch fails to define a σ-valuation. -/
def patchLaw (i : ℕ) : FiniteLaw X := ⟨openCut ρ (u i),openCut_finite ρ (fin i)⟩

theorem patch_le_core (i) : (ρ.patchLaw fin i).carrier ≤ ρ.zeroCore := by
  refine le_sInf ?_
  rintro V ⟨D,c,z⟩
  have eq (x : X) : ρ.patchLaw fin i x = ρ (u i ⊓ (V ⊓ openSub x)) := by
    have n : ρ ((u i ⊓ openSub x) ⊓ D) = 0 := ρ.zeros_lower inf_le_right z
    have h := ρ.cut_add c (u i ⊓ openSub x)
    rw [cut_apply,cut_apply,n,add_zero,inf_assoc,inf_comm (openSub x)] at h
    exact h.symm
  exact carrier_le.mpr fun a b e => by rw [eq,eq,(rel_iff_restrictions _ _ _).mp e]

include full in
theorem patch_zero {a b : X}
    (h : ∀ i, ρ.patchLaw fin i a = ρ.patchLaw fin i (a ⊓ b)) :
    ρ (openSub a ⊓ closedSub b) = 0 := by
  let K := openSub a ⊓ closedSub b
  have k := (openSub_isCompl_closedSub a).inf_sup (closedSub_isCompl_openSub b)
  have e : σSup (fun i => u i ⊓ K) = K := (cut_sup k u).symm.trans (by rw [full,top_inf_eq])
  have z (i) : ρ (u i ⊓ K) = 0 := by
    have t := ρ.cut_add (openSub_isCompl_closedSub b) (u i ⊓ openSub a)
    rw [cut_apply,cut_apply,inf_assoc,inf_assoc,← openSub_inf] at t
    have fe := (ρ.patchLaw fin i).ne_top (a ⊓ b)
    exact (ENNReal.add_right_inj fe).mp (t.trans ((h i).trans (add_zero _).symm))
  change K ∈ ρ.zeros
  rw [← e]
  exact ρ.zeros_closed _ (by rintro _ ⟨i,rfl⟩; exact z i) (Set.countable_range _)

include full in
theorem zeroCore_eq : ρ.zeroCore = ⨆ i, (ρ.patchLaw fin i).carrier := by
  refine le_antisymm ?_ (iSup_le (ρ.patch_le_core fin))
  intro a b h
  have all (i) := ((ρ.patchLaw fin i).carrier_rel a b).mp
    ((iSup_le_iff.mp (le_refl (⨆ j, (ρ.patchLaw fin j).carrier)) i) _ _ h)
  have one (x y : X) (e : ∀ i, ρ.patchLaw fin i x = ρ.patchLaw fin i (x ⊓ y)) :
      ρ.zeroCore ⊓ openSub x ≤ openSub y := by
    apply (openSub_isCompl_closedSub x).le_sup_right_iff_inf_left_le.mp
    rw [sup_comm]
    exact ρ.zeroCore_le (SigmaSublocale.condition_compl x y) (ρ.patch_zero full fin e)
  exact (rel_iff_restrictions _ _ _).mpr (le_antisymm
    (le_inf inf_le_left (one a b fun i => (all i).1))
    (le_inf inf_le_left (one b a fun i => by rw [inf_comm]; exact (all i).2)))

end Cover

variable [ρ.IsSigmaFiniteValuation]

theorem zeroCore_generated : GeneratedByCountableSubcovers
    (SigmaSublocale ρ.zeroCore.Quotient) := by
  obtain ⟨_,_,h,f⟩ := IsSigmaFiniteValuation.exists_cover (μ := ρ)
  rw [ρ.zeroCore_eq h f]
  exact generated_carriers _

theorem sigma_zero_iff_bounded :
    ρ.ZeroTest ↔ BoundedOff ρ.zeros ρ.zeroCore :=
  test_iff_boundedOff ρ.zeros_lower ρ.zeros_closed ρ.zeroCore_selects
    (comapOrderIso _) ρ.zeroCore_generated

def sigmaZeroInterval (h : ρ.ZeroTest) :
    Set.Iic (sSup ρ.zeros) ≃o BoundedJoinIdeal ρ.zeros :=
  sublocaleInterval ρ.zeros_lower ρ.zeros_closed ρ.zeroCore_selects
    (comapOrderIso _) ρ.zeroCore_generated h

theorem sigmaZeroInterval_apply (h : ρ.ZeroTest) (A : Set.Iic (sSup ρ.zeros)) :
    ρ.sigmaZeroInterval h A = trace ρ.zeros_lower A.val := rfl

theorem sigmaZeroInterval_symm (h : ρ.ZeroTest) (I : BoundedJoinIdeal ρ.zeros) :
    ((ρ.sigmaZeroInterval h).symm I).val = I.realize := rfl

theorem sigma_zero_iff_interval :
    ρ.ZeroTest ↔ Nonempty (Set.Iic (sSup ρ.zeros) ≃o BoundedJoinIdeal ρ.zeros) :=
  ⟨fun h => ⟨ρ.sigmaZeroInterval h⟩,fun ⟨e⟩ =>
    ρ.zero_test_of_iso ((comapOrderIso _).trans e)⟩

def sigmaZeroReconstruction (h : ρ.ZeroTest) (cover : sSup ρ.zeros = ⊤) :
    SigmaSublocale X ≃o BoundedJoinIdeal ρ.zeros :=
  let e : SigmaSublocale X ≃o Set.Iic (sSup ρ.zeros) :=
    ⟨⟨fun A => ⟨A,le_top.trans cover.ge⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  e.trans (ρ.sigmaZeroInterval h)

theorem sigmaZeroReconstruction_apply (h : ρ.ZeroTest) (cover : sSup ρ.zeros = ⊤)
    (A : SigmaSublocale X) :
    ρ.sigmaZeroReconstruction h cover A = trace ρ.zeros_lower A := rfl

theorem sigma_zero_trace_iff :
    Function.Bijective (trace ρ.zeros_lower) ↔ ρ.ZeroTest ∧ sSup ρ.zeros = ⊤ :=
  ⟨ρ.zero_trace_necessary,fun ⟨h,c⟩ => (ρ.sigmaZeroReconstruction h c).bijective⟩

omit [ρ.IsSigmaFiniteValuation] in
theorem sigma_finite_of_onOpens [ρ.onOpens.IsSigmaFiniteValuation] :
    ρ.IsSigmaFiniteValuation := by
  obtain ⟨u,m,h,k⟩ := IsSigmaFiniteValuation.exists_cover (μ := ρ.onOpens)
  refine ⟨fun i => openSub (u i),fun _ _ l => openSub_mono (m l),?_,k⟩
  have t := SigmaSublocale.inf_openSub_σSup ⊤ u
  simp only [h,openSub_top,top_inf_eq,SigmaSublocale.iSup_eq_sSup] at t
  exact t.symm

end SigmaValuation
end
