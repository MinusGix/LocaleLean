/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.VisibleRegions
import LocaleLean.Integration.PointExtension
import LocaleLean.Integration.AtomicProbability

/-! # Points are the atoms of the probability band algebra

For every σ-frame, the original points are obtained from fair mixing
alone. The support of an atom is a point, and the band carried by a
point is the corresponding atom.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
variable {U V : Band X}

theorem atom_carries (a : IsAtom A) : CarriesProbability A := by
  let p := Point.ofAtom a
  exact carries_iff_carrier.mpr ⟨pointLaw p,
    IsProbabilityValuation.measure_top (μ := dirac p),
    (point_carrier p).le.trans (Point.kernel_ofAtom a).le⟩

theorem atom_decides (a : IsAtom A) (U : Band X) :
    ofRegion A ≤ U ∨ ofRegion A ≤ Uᶜ := by
  refine generate_complete (fun V => ofRegion A ≤ V ∨ ofRegion A ≤ Vᶜ) ?_ ?_ ?_ U
  · intro x
    have k := openSub_isCompl_closedSub x
    have l : A ≤ SigmaSublocale.openSub x ⊔ SigmaSublocale.closedSub x :=
      le_top.trans k.sup_eq_top.ge
    rcases (atom_or a).mp l with h | h
    · exact Or.inl (region_map.mono h)
    exact Or.inr ((region_map.mono h).trans (region_map.isCompl k).symm.eq_compl.le)
  · intro V h
    rwa [compl_compl,or_comm]
  intro S k
  by_cases m : ∃ V ∈ S, ofRegion A ≤ V
  · obtain ⟨V,h,l⟩ := m
    exact Or.inl (l.trans (le_sSup h))
  rw [compl_sSup]
  exact Or.inr (le_iInf fun V => le_iInf fun h =>
    (k V h).resolve_left fun l => m ⟨V,h,l⟩)

theorem atom_region (a : IsAtom A) : IsAtom (ofRegion A) := by
  refine ⟨fun h => ofRegion_bot_iff.mp h (atom_carries a),fun V l => ?_⟩
  have r := (atom_decides a V).resolve_left l.not_ge
  exact bot_unique (isCompl_compl.disjoint le_rfl (l.le.trans r))

theorem support_atom (u : IsAtom U) : IsAtom U.support := by
  refine ⟨fun e => u.ne_bot (support_bot_iff.mp e),fun A l => ?_⟩
  by_contra n
  apply l.not_ge
  apply basis_regions X
  rintro C ⟨D,k⟩ b
  have i := region_map.isCompl k
  rcases (atom_or u).mp (le_top.trans i.sup_eq_top.ge) with m | m
  · exact support_le.mpr m
  exact (n (bot_unique (k.disjoint b (l.le.trans (support_le.mpr m))))).elim

theorem atom_fixed (a : IsAtom A) : (ofRegion A).support = A :=
  (a.le_iff.mp (support_le.mpr le_rfl)).resolve_left
    (fun e => (atom_region a).ne_bot (support_bot_iff.mp e))

theorem atom_closed (u : IsAtom U) : ofRegion U.support = U :=
  ((atom_region (support_atom u)).le_iff.mp U.le_support).resolve_left u.ne_bot |>.symm

def atoms (X : Type*) [SigmaFrame X] :
    {A : SigmaSublocale X // IsAtom A} ≃ {U : Band X // IsAtom U} where
  toFun A := ⟨_,atom_region A.property⟩
  invFun U := ⟨_,support_atom U.property⟩
  left_inv A := Subtype.ext (atom_fixed A.property)
  right_inv U := Subtype.ext (atom_closed U.property)

/-- No observation, price, marking, basis or separation assumption is needed. -/
def points (X : Type*) [SigmaFrame X] :
    Point X ≃ {U : Band X // IsAtom U} := Point.atomEquiv.trans (atoms X)

theorem atom_le_region (a : IsAtom A) : ofRegion A ≤ ofRegion B ↔ A ≤ B := by
  rw [← support_le,atom_fixed a]

theorem point_le (p : Point X) :
    (points X p).val ≤ ofRegion A ↔ SigmaSublocale.kernel p ≤ A :=
  atom_le_region p.kernel_atom

theorem point_test (p : Point X) (x : X) :
    (points X p).val ≤ observations X x ↔ p x :=
  (point_le p).trans (Point.kernel_le_open_iff p x)

end Band
end SigmaValuation.FiniteLaw
end
