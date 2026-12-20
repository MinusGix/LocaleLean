/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.SublocaleLaws
import LocaleLean.Congruence.Frame

/-! # When is the ordinary outer price a measure?

On an arbitrary σ-frame the exact condition is the existence of
approximate complements on each finite-price open. It is necessary
even for finite additivity of the outer price on disjoint regions.
It implies the three conclusions of Simpson's Theorem 1.
-/

namespace SigmaValuation
open OpenFilter SigmaSublocale SigmaCompleteLattice
open scoped ENNReal
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Cover a finite-price test with a proposed test and a second test
overlapping it by arbitrarily little. -/
def ApproximateComplements : Prop :=
  ∀ w x : X, μ w ≠ ⊤ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ v, w ≤ x ⊔ v ∧ μ (x ⊓ v) < ε

theorem approximate_of_splits
    (split : ∀ (w x : X), μ w ≠ ⊤ →
      μ (w ⊓ x) + μ.outerSub (openSub w ⊓ closedSub x) = μ w) :
    μ.ApproximateComplements := by
  intro w x fin ε pos
  let D := openSub w ⊓ closedSub x
  have cost : μ.outerSub D ≠ ⊤ :=
    ne_top_of_le_ne_top fin (μ.outerSub_le_of_le inf_le_left)
  obtain ⟨u,le,cheap⟩ : ∃ u, D ≤ openSub u ∧ μ u < μ.outerSub D + ε := by
    by_contra! miss
    exact (ENNReal.lt_add_right cost pos.ne').not_ge (_root_.le_iInf₂ miss)
  have cover : w ≤ u ⊔ x := openSub_le_openSub_iff.mp (by
    rw [openSub_sup]
    exact (closedSub_isCompl_openSub x).le_sup_right_iff_inf_left_le.mpr le)
  have s : w ⊓ x ⊔ w ⊓ u = w := by
    rw [← inf_sup_left,sup_comm x,inf_eq_left.mpr cover]
  refine ⟨w ⊓ u,le_trans s.ge (sup_le_sup inf_le_right le_rfl),?_⟩
  have k : w ⊓ x ⊓ (w ⊓ u) = x ⊓ (w ⊓ u) := by
    rw [inf_inf_inf_comm,inf_idem,inf_left_comm]
  apply (ENNReal.add_lt_add_iff_left fin).mp
  calc
    μ w + μ (x ⊓ (w ⊓ u)) = μ (w ⊓ x) + μ (w ⊓ u) := by rw [μ.modular (w ⊓ x) (w ⊓ u),s,k]
    _ < μ (w ⊓ x) + (μ.outerSub D + ε) :=
      (ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top fin (μ.mono inf_le_left))).mpr
        ((μ.mono inf_le_right).trans_lt cheap)
    _ = μ w + ε := by rw [← add_assoc,split w x fin]

theorem approximate_of_additive
    (add : ∀ A B, Disjoint A B → μ.outerSub (A ⊔ B) = μ.outerSub A + μ.outerSub B) :
    μ.ApproximateComplements := by
  apply μ.approximate_of_splits
  intro w x _
  have eq := add (openSub w ⊓ openSub x) (openSub w ⊓ closedSub x)
    ((openSub_isCompl_closedSub x).disjoint.mono inf_le_right inf_le_right)
  rw [← inf_sup_left,openSub_sup_closedSub,inf_top_eq,← openSub_inf,
    μ.outerSub_openSub,μ.outerSub_openSub] at eq
  exact eq.symm

theorem approximate_of_fitted (fit : IsFitted X) : μ.ApproximateComplements :=
  μ.approximate_of_additive fun _ _ d => (μ.outerSubValuation fit).map_sup_of_Disjoint d

namespace ApproximateComplements
variable {μ} (h : μ.ApproximateComplements)
include h

/-- The measure congruence of a sufficiently fine filter is inside
every finite-price region whose neighborhoods belong to that filter.
This replaces the fittedness step of the outer measure proof. -/
theorem below {F : OpenFilter X} {Z : SigmaSublocale X}
    (le : F ≤ neighFilter Z) (fin : μ.outerSub Z < ⊤)
    (cheap : μ.outerFilter F < ⊤) : μ.measureCongr F cheap ≤ Z := by
  obtain ⟨w,sub,price⟩ := exists_finite_mem_of_outerFilter_lt_top
    (show μ.outerFilter (neighFilter Z) < ⊤ from fin)
  intro a b e ε pos
  have rel : Z.rel (a ⊓ b) (a ⊔ b) := Z.trans
    (by simpa using Z.inf_congr e (Z.refl b))
    (by simpa using Z.sup_congr (Z.symm e) (Z.refl b))
  obtain ⟨v,cov,small⟩ := h w (a ⊔ b) price.ne ε pos
  have incl : Z ⊓ closedSub (a ⊔ b) ≤ openSub v := by
    apply (closedSub_isCompl_openSub _).le_sup_right_iff_inf_left_le.mp
    rw [← openSub_sup,sup_comm]
    exact (show Z ≤ openSub w from sub).trans (openSub_mono cov)
  have nz : Z ≤ openSub (a ⊓ b ⊔ v) := by
    rw [openSub_sup]
    have k := Z.le_openSub_sup_closedSub_of_rel rel
    exact (show Z ≤ openSub (a ⊓ b) ⊔ Z ⊓ closedSub (a ⊔ b) by
      rw [sup_inf_left]
      exact le_inf le_sup_right k).trans (sup_le_sup le_rfl incl)
  let t := w ⊓ (a ⊓ b ⊔ v)
  refine ⟨t,F.inf_mem' (le _ sub) (le _ nz),(μ.mono inf_le_left).trans_lt price,?_⟩
  have bound (u : X) (l : u ≤ a ⊔ b) : μ (t ⊓ u) - μ (t ⊓ a ⊓ b) < ε := by
    have step : t ⊓ u ≤ t ⊓ a ⊓ b ⊔ (a ⊔ b) ⊓ v := by
      rw [inf_assoc t a b]
      calc
        t ⊓ u ≤ (t ⊓ u) ⊓ (a ⊓ b ⊔ v) := le_inf le_rfl (inf_le_left.trans inf_le_right)
        _ ≤ _ := by
          rw [inf_sup_left]
          exact sup_le_sup (inf_le_inf_right _ inf_le_left)
            (inf_le_inf_right _ (inf_le_right.trans l))
    exact lt_of_le_of_lt (tsub_le_iff_left.mpr
      ((μ.mono step).trans (μ.map_sup _ _))) small
  exact ⟨bound a le_sup_left,bound b le_sup_right⟩

theorem meet_price {Y Z : SigmaSublocale X} (fy : μ.outerSub Y < ⊤)
    (fz : μ.outerSub Z < ⊤) :
    μ.outerFilter (neighFilter Y ⊓ neighFilter Z) = μ.outerSub (Y ⊓ Z) := by
  have c : μ.outerFilter (neighFilter Y ⊓ neighFilter Z) < ⊤ :=
    (μ.outerFilter_mono inf_le_left).trans_lt fy
  refine le_antisymm ?_ (μ.outerFilter_mono
    (le_inf (neighFilter_mono inf_le_left) (neighFilter_mono inf_le_right)))
  rw [← μ.outerSub_measureCongr c]
  exact μ.outerSub_mono (le_inf (h.below inf_le_left fy c) (h.below inf_le_right fz c))

theorem modular (Y Z : SigmaSublocale X) :
    μ.outerSub Y + μ.outerSub Z = μ.outerSub (Y ⊔ Z) + μ.outerSub (Y ⊓ Z) := by
  by_cases y : μ.outerSub Y = ⊤
  · have t := top_unique (y.ge.trans (μ.outerSub_mono (le_sup_left (b := Z))))
    simp [y,t]
  by_cases z : μ.outerSub Z = ⊤
  · have t := top_unique (z.ge.trans (μ.outerSub_mono (le_sup_right (a := Y))))
    simp [z,t]
  have k := μ.outerFilter_modular (neighFilter Y) (neighFilter Z)
  rw [← neighFilter_sup,h.meet_price (lt_top_iff_ne_top.mpr y) (lt_top_iff_ne_top.mpr z)] at k
  exact k

/-- Ordinary outer extension under the exact overlap criterion. -/
noncomputable def extension (h : μ.ApproximateComplements) :
    SigmaValuation (SigmaSublocale X) where
  toFun := μ.outerSub
  map_bot' := μ.outerSub_bot
  monotone' := fun _ _ le => μ.outerSub_mono le
  modular' := h.modular
  σcontinuous' _ mono := μ.outerSub_σcontinuous mono

theorem extension_apply (Z : SigmaSublocale X) : h.extension Z = μ.outerSub Z := rfl

theorem cocontinuous : h.extension.IsCocontinuousOnFinite := by
  rintro S dir ne ⟨Y,mem,fin⟩
  let T := neighFilter '' S
  have f : μ.outerFilter (InfSet.sInf T) < ⊤ :=
    (μ.outerFilter_mono (_root_.sInf_le (Set.mem_image_of_mem _ mem))).trans_lt fin
  have below : μ.measureCongr _ f ≤ InfSet.sInf S := by
    apply _root_.le_sInf
    intro Z mz
    obtain ⟨W,mw,wy,wz⟩ := dir Y mem Z mz
    exact (h.below (_root_.sInf_le (Set.mem_image_of_mem _ mw))
      ((μ.outerSub_mono wy).trans_lt fin) f).trans wz
  have d : DirectedOn (· ≥ ·) T := dir.mono_comp (fun _ _ sub => neighFilter_mono sub)
  have c : μ.outerFilter (InfSet.sInf T) = ⨅ V ∈ T, μ.outerFilter V :=
    μ.outerFilterValuation_isCocontinuousOnFinite T d (ne.image _)
      ⟨_,Set.mem_image_of_mem _ mem,fin⟩
  change μ.outerSub (InfSet.sInf S) = ⨅ Z ∈ S, μ.outerSub Z
  rw [show (⨅ Z ∈ S, μ.outerSub Z) = μ.outerFilter (InfSet.sInf T) by
    rw [c]; unfold T; rw [iInf_image]; rfl]
  refine le_antisymm ?_ ((μ.outerSub_measureCongr f).ge.trans (μ.outerSub_mono below))
  rw [c]
  refine _root_.le_iInf₂ ?_
  rintro _ ⟨Z,hz,rfl⟩
  exact μ.outerSub_mono (_root_.sInf_le hz)

theorem stable [μ.IsSigmaFiniteValuation] : h.extension.StablySigmaContinuous := by
  obtain ⟨u,mono,full,fin⟩ := IsSigmaFiniteValuation.exists_cover (μ := μ)
  apply h.extension.stablySigmaContinuous_of_exhaustion (u := fun i => openSub (u i))
  · exact fun _ _ le => openSub_mono (mono le)
  · intro i
    rw [h.extension_apply,μ.outerSub_openSub]
    exact fin i
  · intro Z
    have e := inf_openSub_σSup Z u
    rw [full,openSub_top,inf_top_eq,SigmaSublocale.iSup_eq_sSup] at e
    exact e.symm
  intro i f _
  have e := openSub_inf_iSup (u i) f
  rw [SigmaSublocale.iSup_eq_sSup,SigmaSublocale.iSup_eq_sSup] at e
  exact e

end ApproximateComplements

/-- Finite additivity on disjoint pairs is already enough. -/
theorem approximate_iff_additive :
    μ.ApproximateComplements ↔
      ∀ A B, Disjoint A B → μ.outerSub (A ⊔ B) = μ.outerSub A + μ.outerSub B :=
  ⟨fun h _ _ d => h.extension.map_sup_of_Disjoint d,μ.approximate_of_additive⟩

theorem approximate_iff_valuation :
    μ.ApproximateComplements ↔
      ∃ ν : SigmaValuation (SigmaSublocale X), ∀ Z, ν Z = μ.outerSub Z := by
  refine ⟨fun h => ⟨h.extension,h.extension_apply⟩,?_⟩
  rintro ⟨ν,eq⟩
  apply μ.approximate_of_additive
  intro A B d
  rw [← eq,← eq,← eq,ν.map_sup_of_Disjoint d]

theorem approximate_iff_top [μ.IsFiniteValuation] :
    μ.ApproximateComplements ↔
      ∀ x : X, ∀ ε : ℝ≥0∞, 0 < ε → ∃ v, x ⊔ v = ⊤ ∧ μ (x ⊓ v) < ε := by
  constructor
  · intro h x ε pos
    obtain ⟨v,full,small⟩ := h ⊤ x (μ.measure_ne_top _) ε pos
    exact ⟨v,top_unique full,small⟩
  intro h _ x _ ε pos
  obtain ⟨v,full,small⟩ := h x ε pos
  exact ⟨v,le_top.trans full.ge,small⟩

end SigmaValuation
