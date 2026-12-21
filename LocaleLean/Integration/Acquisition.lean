/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceCore

/-! # Acquisition in stages on a fixed event algebra

A placement identifies the observers above its target with a principal
interval of observers above the original base. The inverse on Boolean
hulls takes a displayed price to the price of the corresponding old
class. This works for an arbitrary determining intermediate stage.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning.HullPlacement
open SigmaValuation SigmaCompleteLattice TailLaw ReportFamily Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
  {ν : SigmaValuation Y} [IsFiniteValuation ν] {ρ : SigmaValuation Z}
  {b : X →σ Y} (P : HullPlacement μ fit ν b) (fy : IsFitted Y)

/-- Place the full event algebra of the intermediate observer in the
original one. The two events represented by each old test coincide. -/
def completed : HullPlacement μ fit (mass ν fy) ((embed ν fy).comp b) :=
  Classical.choice ((exists_iff (fit := fit) (fitted_boolean (hull_boolean fy))
    (fun U => (mass_embed ν fy (b U)).trans (P.marginal U))).mpr
      ((P.determines fy).comp (hull_determining fy) (mass_embed ν fy)))

theorem completed_embed (V : Y) : (P.completed fy).map (embed ν fy V) = P.map V :=
  P.commutes (P.completed fy) fy (embed ν fy) (fun _ => rfl) (mass_embed ν fy) V

theorem completed_extend (D) :
    (P.completed fy).map (extend fit fy b P.marginal D) = D := by
  have eq : (P.completed fy).map.comp (extend fit fy b P.marginal) = SigmaFrameHom.id :=
    (hull_determining fit).hom_ext (faithful μ fit)
      (fun A => ((P.completed fy).mass_eq _).trans (extend_mass fit fy b P.marginal A))
      (fun _ => rfl) fun U => by
        rw [SigmaFrameHom.comp_apply, extend_embed, completed_embed, P.over]
        rfl
  exact DFunLike.congr_fun eq D

theorem extend_completed (D) :
    extend fit fy b P.marginal ((P.completed fy).map D) = D := by
  obtain ⟨A, rfl⟩ := (extend_bijective fit fy b P.marginal (P.determines fy)).2 D
  rw [P.completed_extend]

/-- Composition on the same underlying event algebra. -/
def compose {c : Y →σ Z} (Q : HullPlacement ν fy ρ c) :
    HullPlacement μ fit ρ (c.comp b) where
  map := (P.completed fy).map.comp Q.map
  over U := by rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply, Q.over,
    P.completed_embed, P.over]
  mass_eq W := ((P.completed fy).mass_eq _).trans (Q.mass_eq W)

/-- The intermediate stage seen as an observer of X. -/
def observer : Observer μ fit := ⟨_, P.refinement fy⟩

/-- Move the reports of any later stage back into the original hull. -/
def later (S : Observer ν fy) : Set.Ici (P.observer fy) := by
  let T := (P.completed fy).map '' S.val
  have r : Refinement μ fit T := by
    obtain ⟨A, _, α, a, Q, fa, _, e⟩ := realizes S.property
    have t : T = (P.compose fy Q).reports := by
      dsimp only [T]
      rw [← e]
      exact (Set.range_comp (P.completed fy).map Q.map).symm
    exact t.symm ▸ (P.compose fy Q).refinement fa
  refine ⟨⟨T, r⟩, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact ⟨embed ν fy U, S.property.1 (Set.mem_range_self U), P.completed_embed fy U⟩

/-- Factor an observer above the intermediate stage through that stage. -/
def after (T : Set.Ici (P.observer fy)) : Observer ν fy := by
  let M := extend fit fy b P.marginal
  refine ⟨M '' T.val.val, ?_⟩
  obtain ⟨A, _, α, a, R, fa, faith, e⟩ := realizes T.val.property
  have le : P.reports ⊆ R.reports := e.symm ▸ (show P.reports ⊆ T.val.val from T.property)
  obtain ⟨k, ⟨over, km⟩, _⟩ := (P.factors_iff R fy faith).mp le
  let Q : HullPlacement ν fy α k := {
    map := M.comp R.map
    over V := by
      rw [SigmaFrameHom.comp_apply, P.commutes R fy k over km V]
      exact (congrArg M (P.completed_embed fy V).symm).trans (P.extend_completed fy _)
    mass_eq W := (extend_mass fit fy b P.marginal _).trans (R.mass_eq W) }
  rw [← e, reports, ← Set.range_comp]
  exact Q.refinement fa

/-- The entire observer problem after a determining acquisition is the
principal interval above that observer in the original problem. -/
def interval : Observer ν fy ≃o Set.Ici (P.observer fy) where
  toFun := P.later fy
  invFun := P.after fy
  left_inv S := by
    apply Subtype.ext
    change extend fit fy b P.marginal '' ((P.completed fy).map '' S.val) = S.val
    rw [Set.image_image]
    simp only [P.extend_completed, Set.image_id']
  right_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    change (P.completed fy).map '' (extend fit fy b P.marginal '' T.val.val) = T.val.val
    rw [Set.image_image]
    simp only [P.completed_extend, Set.image_id']
  map_rel_iff' := by
    intro S T
    change ((P.completed fy).map '' S.val ⊆ (P.completed fy).map '' T.val) ↔ S.val ⊆ T.val
    exact Set.image_subset_image_iff ((P.completed fy).injective (faithful ν fy))

theorem interval_reports (S : Observer ν fy) :
    (P.interval fy S).val.val = (P.completed fy).map '' S.val := rfl

/-- Pulling a displayed price back to the original event algebra
amounts to requesting the conditional expectation of its class. -/
theorem completed_price (y : L¹ₗ ν) :
    C.pullback (P.completed fy).map (price fy y) =
      price fit (expect fit b P.marginal y) := by
  have v : Version ((embed ν fy).comp b) (P.completed fy).marginal
      (expect fit b P.marginal y) (price fy y) := by
    rw [version_iff_pull fit]
    have e := pullClass_comp fit b P.marginal fy (embed ν fy) (mass_embed ν fy)
      (expect fit b P.marginal y)
    rw [pull_expect fit b P.marginal
      ((determining_iff_classes fit fy b P.marginal).mp (P.determines fy))] at e
    rw [← e]
    exact (version_iff_pull fy _ _).mp (price_spec fy y)
  exact Version.unique fit (faithful μ fit) (v.lift (P.completed fy).map
    (P.completed fy).mass_eq (embed μ fit) (mass_embed μ fit) (P.completed fy).over
    (faithful ν fy)) (price_spec fit _)

theorem completed_cut (y : L¹ₗ ν) (W : Reals) :
    (P.completed fy).map (price fy y W) = price fit (expect fit b P.marginal y) W :=
  DFunLike.congr_fun (P.completed_price fy y) W

variable {κ : Type w} (t : κ → L¹ₗ ν)

/-- Keep the intermediate reports and request just these old classes.
This tests the whole second stage against any proposed report family. -/
theorem price_stage_le {S : Set (Hull μ fit)} (s : ReportFamily (embed μ fit) S) :
    (P.compose fy (prices fy t)).reports ⊆ S ↔
      P.reports ⊆ S ∧ ∀ j W, price fit (expect fit b P.marginal (t j)) W ∈ S := by
  constructor
  · intro le
    constructor
    · rintro _ ⟨V, rfl⟩
      exact le ⟨base fy t V, P.completed_embed fy V⟩
    intro j W
    exact le ⟨readout fy t j W, P.completed_cut fy (t j) W⟩
  rintro ⟨sub, read⟩ _ ⟨⟨F, h⟩, rfl⟩
  change (P.completed fy).map F ∈ S
  induction h with
  | old V => rw [P.completed_embed]; exact sub (Set.mem_range_self V)
  | read j W => rw [P.completed_cut]; exact read j W
  | meet _ _ a d => rw [map_inf]; exact s.inf a d
  | union _ _ a d => rw [SigmaFrameHom.map_sup]; exact s.sup a d
  | join f _ ih => rw [SigmaFrameHom.map_σSup]; exact s.join _ ih

theorem price_stage :
    (P.compose fy (prices fy t)).reports = generated (embed μ fit)
      (P.reports ∪ priceReports fit (fun j => expect fit b P.marginal (t j))) := by
  have s := (P.compose fy (prices fy t)).family
  obtain ⟨sub, reads⟩ := (P.price_stage_le fy t s).mp Set.Subset.rfl
  refine le_antisymm ((P.price_stage_le fy t (generated_family _ _)).mpr
    ⟨?_, fun j W => ?_⟩) (generated_le s (Set.union_subset sub (priceReports_le fit s reads)))
  · exact Set.Subset.trans Set.subset_union_left (subset_generated _ _)
  exact subset_generated _ _ (.inr (Test.read j W))

section Two
variable (fit : IsFitted X) {ι : Type v} (s : ι → L¹ₗ μ) (t : κ → L¹ₗ (law fit s))

/-- One family over the original base, with the second request
transported back by the inverse isometry on signed classes. -/
def combined : ι ⊕ κ → L¹ₗ μ :=
  Sum.elim s (fun j => expect fit (base fit s) (law_base fit s) (t j))

/-- The observer from making the two price requests in order. -/
def successive :=
  (prices fit s).compose (fitted fit s) (prices (fitted fit s) t)

theorem successive_reports :
    (successive fit s t).reports = (prices fit (combined fit s t)).reports := by
  refine le_antisymm (((prices fit s).price_stage_le (fitted fit s) t
    (prices fit (combined fit s t)).family).mpr ⟨?_, ?_⟩) ?_
  · rw [price_reports, price_reports]
    exact priceReports_le fit (priceReports_refinement fit (combined fit s t) |>.family fit)
      (fun i W => Test.read (Sum.inl i) W)
  · rw [price_reports]
    exact fun j W => Test.read (Sum.inr j) W
  obtain ⟨left, right⟩ :=
    ((prices fit s).price_stage_le (fitted fit s) t (successive fit s t).family).mp Set.Subset.rfl
  rw [price_reports] at left ⊢
  apply priceReports_le fit (successive fit s t).family
  rintro (i | j) W
  · exact left (Test.read i W)
  exact right j W

local notation "ft" => fitted fit s
local notation "D" => combined fit s t

/-- Two-stage acquisition and its single family give isomorphic
measured observers over the old reports, matching both readouts. -/
theorem successive_iso :
    ∃ (k : Space ft t →σ Space fit D) (l : Space fit D →σ Space ft t),
      (∀ U, k (base ft t (base fit s U)) = base fit D U) ∧
      (∀ V, law fit D (k V) = law ft t V) ∧
      l.comp k = SigmaFrameHom.id ∧ k.comp l = SigmaFrameHom.id ∧
      (∀ i W, k (base ft t (readout fit s i W)) = readout fit D (.inl i) W) ∧
      ∀ j W, k (readout ft t j W) = readout fit D (.inr j) W := by
  obtain ⟨k, l, over, km, lk, kl⟩ := (successive fit s t).iso_of_eq (prices fit D)
    (fitted ft t) (fitted fit D) (law_faithful ft t) (law_faithful fit D)
    (successive_reports fit s t)
  have e := (successive fit s t).commutes (prices fit D) (fitted ft t) k over km
  have inj := (prices fit D).injective (law_faithful fit D)
  refine ⟨k, l, over, km, lk, kl,
    fun i W => inj ((e _).trans ?_), fun j W => inj ((e _).trans ?_)⟩
  · exact (prices fit s).completed_embed ft (readout fit s i W)
  exact (prices fit s).completed_cut ft (t j) W

end Two

end
end LocaleLean.Integration.Conditioning.HullPlacement
