/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeRarity
import LocaleLean.Integration.TracePresentation

/-! # Recovering a region from its internally rare parts

The order on these parts determines the whole lower interval,
including all its isomorphisms. The conclusion holds even for a
nonempty region admitting no probability, such as a boundary.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

theorem rareParts_cover (g : GeneratedByCountableSubcovers L)
    (h : ∀ k, HasCountableSubcover k → k ≤ Y → RareAt Y k) :
    sSup (rareParts Y) = Y :=
  le_antisymm (sSup_le fun _ m => m.1)
    (g _ _ fun k c l => le_sSup (show k ∈ rareParts Y from ⟨l,h k c l⟩))

noncomputable def rareTrace (g : GeneratedByCountableSubcovers L)
    (c : ∀ S ⊆ rareParts Y, S.Countable → sSup S ∈ rareParts Y)
    (t : sSup (rareParts Y) = Y) :
    TracePresentation (Set.Iic Y) (rareParts Y) where
  part := OrderEmbedding.ofMapLEIff (fun z => ⟨_,z.property.1⟩) fun _ _ => Iff.rfl
  ideals := (Set.orderIsoOfEq _ _ (congrArg Set.Iic t.symm)).trans
    (BoundedJoinIdeal.intervalIso g (rareParts_lower Y) c)
  mem _ _ := Iff.rfl

theorem rareTrace_range (g : GeneratedByCountableSubcovers L)
    (c : ∀ S ⊆ rareParts Y, S.Countable → sSup S ∈ rareParts Y)
    (t : sSup (rareParts Y) = Y) (z : Set.Iic Y) :
    z ∈ Set.range (rareTrace g c t).part ↔ IsRare z := by
  rw [rareAt_iic]
  refine ⟨?_,fun a => ⟨⟨_,z.property,a⟩,rfl⟩⟩
  rintro ⟨p,rfl⟩
  exact p.property.2

end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y : SigmaSublocale X} (r : RegularMeet ℕ Y)
include f g b r

theorem rareAt_of_small_null {K : L} (z : μ.outerSub K = 0)
    (c : HasCountableSubcover K) : RareAt Y K := by
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨C,t,l,n⟩
  obtain ⟨R,k,e⟩ := r.cut t
  exact n (e.trans (disjoint_of_null f g b z c R k (e.ge.trans l)))

theorem rare_cover_of_null (z : μ.outerSub Y = 0) : SupSet.sSup (rareParts Y) = Y :=
  rareParts_cover b.generated (fun _ c l =>
    rareAt_of_small_null f g b r (μ.nullPieces_lower l z) c)

def recover_of_null (z : μ.outerSub Y = 0) : Set.Iic Y ≃o BoundedJoinIdeal (rareParts Y) :=
  (rareTrace b.generated (rareParts_closed f g b r) (rare_cover_of_null f g b r z)).ideals

include a

theorem rareAt_of_small {K : L} (c : HasCountableSubcover K) : RareAt Y K :=
  rareAt_of_small_null f g b r (small_null (μ := μ) g a b c) c

theorem rare_cover : SupSet.sSup (rareParts Y) = Y :=
  rareParts_cover b.generated (fun _ c _ => rareAt_of_small f g a b r c)

def trace : TracePresentation (Set.Iic Y) (rareParts Y) :=
  rareTrace b.generated (rareParts_closed f g b r) (rare_cover f g a b r)

def recover : Set.Iic Y ≃o BoundedJoinIdeal (rareParts Y) :=
  (trace f g a b r).ideals

theorem mem_recover (x : Set.Iic Y) (p : rareParts Y) :
    p ∈ (recover f g a b r x).val ↔ p.val ≤ x.val := Iff.rfl

variable {Z : Type*} [SigmaFrame Z] {ν : SigmaValuation Z} [ν.IsFiniteValuation]
  (u : Random.IsFaithful ν) (j : ClopenGenerated Z)
  (d : ∀ T : SigmaSublocale Z, ¬ IsAtom T) (q : SigmaFrame.HasCountableBasis Z)
  {T : SigmaSublocale Z} (s : RegularMeet ℕ T)

def isoEquiv : (rareParts Y ≃o ↥(rareParts T)) ≃ (Set.Iic Y ≃o Set.Iic T) :=
  (trace f g a b r).isoEquiv (trace u j d q s) (by
    intro e W
    unfold trace
    rw [rareTrace_range,rareTrace_range,IsRare.map_iff])

include u j d q s in
theorem isoEquiv_apply (e : rareParts Y ≃o ↥(rareParts T)) (p : rareParts Y) :
    (isoEquiv f g a b r u j d q s e ⟨p.val,p.property.1⟩).val = (e p).val :=
  congrArg Subtype.val ((trace f g a b r).extend_part (trace u j d q s) e p)

end SigmaValuation.RegularAvoidance
end
