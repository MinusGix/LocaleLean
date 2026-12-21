/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinSeparation
import LocaleLean.Integration.UpperMapLifting
import LocaleLean.Integration.MeetRetractions
import LocaleLean.Integration.BinaryOverlaps

/-! # Sharpness of the boundary condition for lifting

For an upper interval based at a null region T on the coin, the
absence of nonempty binary regular intersections in T is equivalent
to lifting every incoming isomorphism. The necessity still holds
with fair prices imposed on both intervals.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness Quotients

namespace Splits
variable {B : SigmaSublocale RandomOpens} {F : SigmaSublocale RandomOpens →
  SigmaSublocale RandomOpens} (s : Splits B F)
include s

theorem lifts (l : B ≤ T) : Lifts (s.upper l) F := by
  refine ⟨s.coframe,fun x => Subtype.ext ?_⟩
  change F T ⊔ F x ⊓ ⊤ = F (T ⊔ x ⊓ ⊤)
  rw [inf_top_eq,inf_top_eq,s.coframe.map_sup]

theorem inv_price (l : B ≤ T) (x : Set.Icc (F T) ⊤) :
    p ((s.upper l).symm x).val = p x.val := by
  obtain ⟨y,rfl⟩ := (s.upper l).surjective x
  rw [OrderIso.symm_apply_apply,s.upper_price]

theorem no_inverse (l : B ≤ T) (v : IsRare T) (k : RegularMeet ℕ B) (n : B ≠ ⊥) :
    ¬ ∃ G, Lifts (s.upper l).symm G := by
  rintro ⟨G,g⟩
  have d := (s.lifts l).left_inverse g v (basis_regions X)
  exact n (s.coframe.reflect_without g.1 d s.small B le_rfl k)

end Splits

def Priced {A B : SigmaSublocale RandomOpens} (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤) :=
  ∀ x, p (e x).val = p x.val

theorem bad_incoming (z : p T = 0) (d : T ∉ withoutMeets Bool L) :
    ∃ A, p A = 0 ∧ ∃ e : Set.Icc A ⊤ ≃o Set.Icc T ⊤, Priced e ∧ ¬ ∃ G, Lifts e G := by
  have v := (Random.null_iff_rare μ random_fitted randomValuation_faithful _).mp z
  have k : ¬ NoBoundary T := fun h =>
    d ((FiniteLaw.withoutPairs_iff random_clopen_cover random_basis faithful).mpr ⟨v,h⟩)
  unfold NoBoundary at k
  push Not at k
  obtain ⟨x,l,n⟩ := k
  obtain ⟨F,s⟩ := separates (hnot_hnot_hnot x) n
  exact ⟨_,(s.price T).trans z,(s.upper l).symm,s.inv_price l,
    s.no_inverse l v (boundary_meet x).sequence n⟩

theorem all_incoming (h : T ∈ withoutMeets Bool L) (e : Set.Icc U ⊤ ≃o Set.Icc T ⊤) :
    ∃! F, Lifts e F :=
  lift_incoming e (rare_of_withoutMeets h) (noBoundary_of_withoutMeets h)
    (basis_regions X) countableMeets_bot (hitTests_regions random_basis).sound

theorem incoming_iff (z : p T = 0) :
    (∀ A, p A = 0 → ∀ e : Set.Icc A ⊤ ≃o Set.Icc T ⊤, Priced e → ∃ F, Lifts e F) ↔
    T ∈ withoutMeets Bool L := by
  refine ⟨fun k => ?_,fun h _ _ e _ => (all_incoming h e).exists⟩
  by_contra n
  obtain ⟨A,v,e,b,d⟩ := bad_incoming z n
  exact d (k A v e b)

end Separation
end CantorSpace.NullPieces
end
