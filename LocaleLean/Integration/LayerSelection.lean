/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedLayers

/-! # Selecting fresh closed pieces at prescribed price -/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

/-- Split a cost along a complemented pair. -/
theorem amount_decompose (μ : FiniteLaw X) (h : IsCompl F G) (A : L) :
    amount μ (F ⊓ A) + amount μ (G ⊓ A) = amount μ A := by
  rw [← amount_sum μ (h.disjoint.mono inf_le_left inf_le_left),
    ← inf_sup_right,h.sup_eq_top,top_inf_eq]

namespace Layers
variable (D : Layers T) {r : ℝ}

include D in
theorem approx (z : μ.price T = 0) (p : 0 < r) :
    ∃ F A, D.Eligible F ∧ IsCompl F A ∧ amount μ A < r := by
  let S : Set L := {A | ∃ F, D.Eligible F ∧ IsCompl F A}
  have l : InfSet.sInf S ≤ T := by
    apply D.cover
    intro i
    obtain ⟨A,c⟩ := (D.closed i).comp
    exact c.symm.disjoint.mono_left (_root_.sInf_le (s := S) ⟨_,D.eligible i,c⟩)
  have y : μ.price (InfSet.sInf S) < ENNReal.ofReal r :=
    (μ.price_mono l).trans_lt (by rw [z]; exact ENNReal.ofReal_pos.mpr p)
  have d : DirectedOn (· ≥ ·) S := by
    rintro A ⟨F,h,f⟩ B ⟨G,k,g⟩
    exact ⟨_,⟨_,h.sup k,f.sup_inf g⟩,inf_le_left,inf_le_right⟩
  rw [μ.price_cocontinuous S d ⟨⊤,⊥,Eligible.bot,isCompl_bot_top⟩] at y
  obtain ⟨A,b⟩ := _root_.iInf_lt_iff.mp y
  obtain ⟨⟨F,h,f⟩,q⟩ := _root_.iInf_lt_iff.mp b
  exact ⟨_,_,h,f,(ENNReal.lt_ofReal_iff_toReal_lt (μ.price_ne_top A)).mp q⟩

/-- Room outside a protected part is sufficient to select the new
closed piece, with no prescribed lower bound on its size. -/
theorem available (s : Splittable μ) (z : μ.price T = 0) (p : Closed F)
    (n : 0 ≤ r) (l : amount μ (F ⊓ mask b) < cost μ.val b - r) :
    ∃ G, D.Eligible G ∧ Disjoint G F ∧ G ≤ mask b ∧ amount μ G = r := by
  obtain ⟨c,h,u,v⟩ := s.space p l
  obtain ⟨G,H,t,k,q⟩ := D.approx z (sub_pos.mpr v)
  have w := amount_decompose μ k (mask c)
  rw [amount_mask] at w
  have e := amount_mono μ (inf_le_left : H ⊓ mask c ≤ H)
  obtain ⟨d,j⟩ := s.cut_closed (t.cut c).closed n (by linarith)
  exact ⟨_,(t.cut c).cut d,u.mono_left (inf_le_left.trans inf_le_right),
    inf_le_left.trans (inf_le_right.trans (mask_mono h)),j⟩

end Layers

end LocaleLean.Integration.NullMatching
end
