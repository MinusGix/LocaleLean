/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareAntichain
import LocaleLean.Integration.RelativeRarity
import LocaleLean.Integration.NoExactPart

/-! # Inside a rare countable meet, relative tests detect internal rarity

For an exact ambient region this identifies its internal rare ideal
with the trace of the ambient ideal of regions with no nonzero exact part.
No valuation is needed.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {A : SigmaSublocale X}
local notation "L" => SigmaSublocale X

theorem of_exact (y : Y.IsGDelta) : RegularMeet ℕ Y := by
  obtain ⟨U,h⟩ := y
  refine ⟨fun i => openSub (U i),fun i => ?_,h.trans (iInf_eq_sInf _)⟩
  rw [(openSub_isCompl_closedSub _).hnot_eq,(closedSub_isCompl_openSub _).hnot_eq]

include g b

theorem relative_test_iff (h : RegularMeet ℕ Y) (r : IsRare Y) :
    RareAt Y K ↔ ∀ A ≤ K, RelativeTests A Y → A = ⊥ := by
  constructor
  · intro t A l s
    exact (t.down l).test_empty (basis_regions X) s fun T m =>
      rareAt_join g b (regularMeet_tests h s) T (RareAt.down r (_root_.iSup_le m))
  intro k
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨c,w,l,n⟩
  exact n (k _ l ⟨fun _ => c,fun _ => w,by rw [_root_.iInf_const]⟩)

theorem no_exact (h : RegularMeet ℕ Y) (r : IsRare Y) (l : K ≤ Y) (t : RareAt Y K) :
    K.NoGDeltaPart := by
  intro A p w
  apply (relative_test_iff g b h r).mp t _ p
  exact (relative_iff_gdelta (Conditioning.fitted_of_clopens g)).mpr
    ⟨A,w,(inf_eq_right.mpr (p.trans l)).symm⟩

theorem exact_ideal (y : Y.IsGDelta) (r : IsRare Y) (l : K ≤ Y) :
    RareAt Y K ↔ K.NoGDeltaPart := by
  refine ⟨no_exact g b (of_exact y) r l,fun h => ?_⟩
  apply (rareAt_iff_noCut (basis_regions X)).mpr
  rintro ⟨c,w,m,n⟩
  exact n (h _ m (y.cut (Conditioning.fitted_of_clopens g) w))


end SigmaValuation.RegularAvoidance
end
