/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedDivisibility

/-! # Clopen interpolation at prescribed total price -/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

namespace Splittable
variable (s : Splittable μ) {r : ℝ}
include s

theorem envelope (m : amount μ A < r) : ∃ u, A ≤ openSub u ∧ (μ u).toReal < r := by
  have v := (ENNReal.lt_ofReal_iff_toReal_lt (μ.price_ne_top A)).mpr m
  rw [s.ordinary] at v
  obtain ⟨u,j⟩ := _root_.iInf_lt_iff.mp v
  obtain ⟨p,k⟩ := _root_.iInf_lt_iff.mp j
  exact ⟨_,p,(ENNReal.lt_ofReal_iff_toReal_lt (μ.ne_top u)).mp k⟩

theorem tube (h : Closed A) (m : A ≤ mask b) (l : amount μ A < r) :
    ∃ c ≤ b, A ≤ mask c ∧ cost μ.val c < r := by
  obtain ⟨u,v,t⟩ := s.envelope l
  obtain ⟨c,j,p⟩ := h.between s v
  refine ⟨c ⊓ b,inf_le_right,by rw [mask_inf]; exact le_inf j m,?_⟩
  exact lt_of_le_of_lt (mono μ.val inf_le_left)
    (lt_of_le_of_lt (ENNReal.toReal_mono (μ.ne_top _) (μ.val.mono p)) t)

theorem fill (l : a ≤ b) (ha : cost μ.val a ≤ r) (hb : r ≤ cost μ.val b) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ cost μ.val d = r := by
  have m := ClopenCuts.split μ.val b a
  rw [inf_eq_right.mpr l] at m
  obtain ⟨d,sub,k⟩ := cut s.faith s.gen s.atoms (b ⊓ aᶜ)
    (sub_nonneg.mpr ha) (show r - cost μ.val a ≤ _ by linarith)
  have u := ClopenCuts.add μ.val a d
  rw [(disjoint_compl_right.mono_right (sub.trans inf_le_right)).eq_bot,zero] at u
  exact ⟨a ⊔ d,le_sup_left,sup_le l (sub.trans inf_le_left),by linarith⟩

/-- Fit a test around two closed requirements in one cell. The strict gaps
allow open neighbourhoods of the requirements on either side. -/
theorem prescribe (p : Closed A) (q : Closed B) (m : Disjoint A B)
    (k : A ⊔ B ≤ mask b) (lo : amount μ A < r) (hi : amount μ B < cost μ.val b - r) :
    ∃ d ≤ b, A ≤ mask d ∧ B ≤ mask dᶜ ∧ cost μ.val d = r := by
  obtain ⟨e,i,j⟩ := p.separate q s m
  obtain ⟨a,h,u,v⟩ := s.tube p (b := b ⊓ e)
    (by rw [mask_inf]; exact le_inf (le_sup_left.trans k) i) lo
  obtain ⟨c,g,w,z⟩ := s.tube q (b := b ⊓ eᶜ)
    (by rw [mask_inf]; exact le_inf (le_sup_right.trans k) j) hi
  have t := ClopenCuts.split μ.val b c
  rw [inf_eq_right.mpr (g.trans inf_le_left)] at t
  have d : a ≤ cᶜ := le_compl_iff_disjoint_right.mpr
    (disjoint_compl_right.mono (h.trans inf_le_right) (g.trans inf_le_right))
  obtain ⟨f,hf,lf,ef⟩ := s.fill (le_inf (h.trans inf_le_left) d) v.le (by linarith)
  exact ⟨f,lf.trans inf_le_left,u.trans (mask_mono hf),
    w.trans (mask_mono (le_compl_comm.mp (lf.trans inf_le_right))),ef⟩

end Splittable

end LocaleLean.Integration.NullMatching
end
