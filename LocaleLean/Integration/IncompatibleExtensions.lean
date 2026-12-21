/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WideWedge

/-! # Two extensions with no common probability upper bound

Join two copies of the attached space at their unchargeable tips.
Each of two laws puts all mass on its own copy. Every finite law
adds the prices of the two copies, even though they meet in an atom.
-/

namespace SigmaFrame.Wedge
open SigmaSublocale (kernel)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (p : Point X) (q : Point Y)

theorem parts_cover : kernel (first p q) ⊔ kernel (second p q) = ⊤ := by
  apply top_unique
  intro a b h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem parts_meet : kernel (first p q) ⊓ kernel (second p q) = kernel (joint p q) := by
  let Z := kernel (first p q) ⊓ kernel (second p q)
  refine le_antisymm ?_ (le_inf (fun _ _ e => congrArg p e) ?_)
  · intro a b (r : p (fst p q a) = p (fst p q b))
    let c : Wedge p q := ⟨(fst p q a,snd p q b),r.trans (agree p q b)⟩
    have l : Z ≤ kernel (first p q) := inf_le_left
    have k : Z ≤ kernel (second p q) := inf_le_right
    exact Z.trans (l a c rfl) (k c b rfl)
  rw [joint_eq]
  exact fun _ _ e => congrArg q e

end SigmaFrame.Wedge

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section
open SigmaFrame.Wedge SigmaValuation.FiniteLaw

abbrev base := Attached RationalRays.cut
abbrev p := tip RationalRays.cut
abbrev doubled := SigmaFrame.Wedge p p
abbrev glued := joint p p
abbrev left := first p p
abbrev right := second p p
abbrev cubeMap := project RationalRays.cut

theorem away_left : Away (cubeMap.comp left) := by
  intro a n
  obtain ⟨b,e,l⟩ := away_project RationalRays.cut a n
  have t : ¬ p b := by change origin ∉ (cubeMap b).val; rwa [show cubeMap b = a from e]
  exact ⟨⟨(b,⊥),(eq_false t).trans p.map_bot.symm⟩,e,fun _ le => ⟨l _ le,bot_le⟩⟩

theorem away_right : Away (cubeMap.comp right) := by
  intro a n
  obtain ⟨b,e,l⟩ := away_project RationalRays.cut a n
  have t : ¬ p b := by change origin ∉ (cubeMap b).val; rwa [show cubeMap b = a from e]
  exact ⟨⟨(⊥,b),p.map_bot.trans (eq_false t).symm⟩,e,fun _ le => ⟨bot_le,l _ le⟩⟩

abbrev leftLaw := push (cubeMap.comp left) nontrivial_width (away_detects away_left)
abbrev rightLaw := push (cubeMap.comp right) nontrivial_width (away_detects away_right)

theorem left_opens : leftLaw.onOpens = dirac glued := push_opens _ _ _

theorem right_opens : rightLaw.onOpens = dirac glued := by
  rw [show glued = p.comp right from joint_eq _ _]
  exact push_opens _ _ _

theorem full_side (s : doubled →σ base) (k : Away (cubeMap.comp s)) :
    push (cubeMap.comp s) nontrivial_width (away_detects k) (kernel s) = 1 := by
  have eq : pullback (cubeMap.comp s) (kernel s) = ⊤ := by
    apply top_unique
    exact le_pullback_of_forall _ _ _ (fun _ _ e => congrArg cubeMap e)
  change extension ∅ (pullback (cubeMap.comp s) (kernel s)) = 1
  rw [eq,IsProbabilityValuation.measure_top]

theorem parts_total (ρ : SigmaValuation (SigmaSublocale doubled)) [ρ.IsFiniteValuation] :
    ρ (kernel left) + ρ (kernel right) = ρ ⊤ := by
  have n : ¬ (pointLaw glued).BooleanContinuity := fun h =>
    RationalRays.cut_fails ((canonical_iff _).mp ((joint_iff _ _).mp h).1)
  have z : ρ (kernel glued) = 0 := Classical.byContradiction fun pos =>
    n ((point_iff_charged _).mpr ⟨ρ,inferInstance,pos⟩)
  rw [ρ.modular,parts_cover,parts_meet,z,add_zero]

theorem no_upper (ρ : SigmaValuation (SigmaSublocale doubled)) [ρ.IsProbabilityValuation]
    (l : ∀ A, leftLaw A ≤ ρ A) (r : ∀ A, rightLaw A ≤ ρ A) : False := by
  have le : (1 : ℝ≥0∞) + 1 ≤ 1 := calc
    _ = leftLaw (kernel left) + rightLaw (kernel right) :=
      congrArg₂ (· + ·) (full_side _ away_left).symm (full_side _ away_right).symm
    _ ≤ _ := add_le_add (l _) (r _)
    _ = _ := (parts_total _).trans IsProbabilityValuation.measure_top
  norm_num at le

theorem incompatible :
    ∃ μ ν : SigmaValuation (SigmaSublocale doubled),
      μ.IsProbabilityValuation ∧ ν.IsProbabilityValuation ∧
      μ.onOpens = dirac glued ∧ ν.onOpens = dirac glued ∧
      ¬ ∃ ρ : SigmaValuation (SigmaSublocale doubled), ρ.IsProbabilityValuation ∧
        (∀ A, μ A ≤ ρ A) ∧ (∀ A, ν A ≤ ρ A) := by
  refine ⟨leftLaw,rightLaw,inferInstance,inferInstance,left_opens,right_opens,?_⟩
  rintro ⟨ρ,_,l,r⟩
  exact no_upper ρ l r

end
end LocaleLean.Integration.WideCube
