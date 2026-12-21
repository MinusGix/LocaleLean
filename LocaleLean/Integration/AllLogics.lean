/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.KernelPresentation
import LocaleLean.Integration.FaithfulRegions
import LocaleLean.Integration.RegularLogic

/-! # All observable families inside a faithful fitted region lattice

The conditions on a candidate subset use only the order. In particular
no law, basis or labels are inputs. They detect every presentation,
with fittedness and regularity as optional additional tests.
-/

open SigmaSublocale (openSub IsFitted)
open SigmaValuation SigmaCompleteLattice

theorem Random.IsFaithful.eq_of_complemented {X : Type*} [SigmaFrame X]
    {μ : SigmaValuation X} [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)
    (fit : IsFitted X) {A B : SigmaSublocale X}
    (ca : IsComplemented A) (cb : IsComplemented B) (le : A ≤ B)
    (eq : μ.outerSub A = μ.outerSub B) : A = B := by
  obtain ⟨C,h⟩ := ca
  have add : μ.outerSub (A ⊔ B ⊓ C) = μ.outerSub A + μ.outerSub (B ⊓ C) :=
    (μ.outerSubValuation fit).map_sup_of_Disjoint (h.disjoint.mono_right inf_le_right)
  rw [sup_inf_left,sup_eq_right.mpr le,h.sup_eq_top,inf_top_eq,← eq] at add
  have z := (ENNReal.add_right_inj (ne_top_of_le_ne_top (μ.measure_ne_top _)
    (μ.outerSub_le_top _))).mp (add.symm.trans (add_zero _).symm)
  exact le_antisymm le (h.le_left_iff.mpr (disjoint_iff.mpr
    ((Random.faithful_iff_complemented μ fit).mp faith _ (cb.inf ⟨_,h.symm⟩) z)))

/-- Faithfulness of the transported law does not require fittedness
of the receiving logic. Equality of outer prices is a further question. -/
theorem SigmaValuation.along_strict {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    {μ : SigmaValuation X} [μ.IsFiniteValuation] (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (e : SigmaSublocale Y ≃o SigmaSublocale X) :
    Random.IsFaithful (μ.along fit e) := by
  intro a b le eq
  have c (u : Y) : IsComplemented (e (openSub u)) :=
    ⟨_,e.isCompl_iff.mp (openSub_isCompl_closedSub _)⟩
  exact le_antisymm le (SigmaSublocale.openSub_le_openSub_iff.mp (e.le_iff_le.mp
    (faith.eq_of_complemented fit (c a) (c b) (e.monotone (SigmaSublocale.openSub_mono le))
      eq).ge))

namespace Observable
open LocaleLean.Integration
variable {L : Type*} [CompleteLattice L]

/-- Unlabeled test for *all* observable families. Complements here
are taken in the entire lattice. -/
structure KernelFamily (S : Set L) : Prop where
  bot : ⊥ ∈ S
  top : ⊤ ∈ S
  inf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S
  sup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S
  join : ∀ f : ℕ → L, (∀ i, f i ∈ S) → (⨆ i, f i) ∈ S
  local_join : ∀ (f : ℕ → L), (∀ i, f i ∈ S) → ∀ z : L, z ⊓ (⨆ i, f i) = ⨆ i, z ⊓ f i
  complemented : ∀ a ∈ S, IsComplemented a
  detect : ∀ x y, (∀ a ∈ S, ∀ b ∈ S, x ⊓ a = x ⊓ b → y ⊓ a = y ⊓ b) → y ≤ x
  clear : ∀ u ∈ S, ∃ z, ∀ a ∈ S, ∀ b ∈ S,
    z ⊓ a = z ⊓ b ↔ ∀ d ∈ S, a ⊓ d ≤ u ↔ b ⊓ d ≤ u

/-- The extra test for fittedness. -/
def FittedFamily (S : Set L) : Prop :=
  ∀ y z, (∀ v ∈ S, y ≤ v → z ≤ v) → z ≤ y

/-- The extra test for regularity. Use complements *in S*. -/
def RegularFamily (S : Set L) : Prop :=
  ∀ a ∈ S, ∃ f : ℕ → L, (∀ i, f i ∈ S ∧ ∃ v ∈ S, IsCompl (f i) v) ∧ (⨆ i, f i) = a

namespace KernelFamily
variable {S : Set L} (h : KernelFamily S)

/-- Inherited operations. -/
@[instance_reducible]
noncomputable def logic : SigmaFrame S where
  inf a b := ⟨_,h.inf _ a.property _ b.property⟩
  sup a b := ⟨_,h.sup _ a.property _ b.property⟩
  top := ⟨_,h.top⟩
  bot := ⟨_,h.bot⟩
  inf_le_left _ _ := inf_le_left (α := L)
  inf_le_right _ _ := inf_le_right (α := L)
  le_inf _ _ _ f g := le_inf (α := L) f g
  le_sup_left _ _ := le_sup_left (α := L)
  le_sup_right _ _ := le_sup_right (α := L)
  sup_le _ _ _ f g := sup_le (α := L) f g
  le_top _ := le_top (α := L)
  bot_le _ := bot_le (α := L)
  σSup f := ⟨_,h.join (fun i => (f i).val) fun i => (f i).property⟩
  le_σSup f i := le_iSup (fun j => (f j).val) i
  σSup_le _ _ hh := iSup_le (α := L) hh
  inf_σSup_le a f := (h.local_join (fun i => (f i).val) (fun i => (f i).property) a.val).le

theorem laws :
    letI := h.logic
    LocalLaws (Subtype.val : S → L) := by
  let := h.logic
  exact ⟨rfl,rfl,fun _ _ => rfl,fun z f =>
    h.local_join (fun i => (f i).val) (fun i => (f i).property) z⟩

variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (fit : IsFitted X)
  (e : L ≃o SigmaSublocale X)

/-- Restrict a region valuation to the candidate observations. -/
noncomputable def law :
    letI := h.logic
    SigmaValuation S := by
  let := h.logic
  let ρ := (μ.outerSubValuation fit).reindex e
  exact {
    toFun := fun a => ρ a.val
    map_bot' := ρ.map_bot
    monotone' := fun _ _ le => ρ.mono le
    modular' := fun a b => ρ.modular a.val b.val
    σcontinuous' := fun f m => ρ.σcontinuous (f := fun i => (f i).val) m }

variable [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)
include fit e faith

theorem strict :
    letI := h.logic
    Random.IsFaithful (h.law μ fit e) := by
  let := h.logic
  have c (a : S) : IsComplemented (e a.val) := by
    obtain ⟨_,d⟩ := h.complemented a a.property
    exact ⟨_,e.isCompl_iff.mp d⟩
  exact fun a b le eq => Subtype.ext (e.injective
    (faith.eq_of_complemented fit (c a) (c b) (e.monotone le) eq))

theorem presents :
    letI := h.logic
    KernelPresentation (Subtype.val : S → L) := by
  let := h.logic
  refine h.laws.principal (h.strict μ fit e faith).principalIdeals ?_ ?_ ?_
  · intro a
    obtain ⟨_,d⟩ := h.complemented a a.property
    have k := StableCut.map e.symm
      (StableCut.of_complemented (show IsComplemented (e a.val) from ⟨_,e.isCompl_iff.mp d⟩))
    rwa [e.symm_apply_apply] at k
  · exact fun x y sub => h.detect _ _ fun a ha b hb => sub ⟨a,ha⟩ ⟨b,hb⟩
  intro u
  obtain ⟨z,k⟩ := h.clear u u.property
  refine ⟨z,fun a b => ?_⟩
  exact (k _ a.property _ b.property).trans
    ⟨fun q d => q _ d.property,fun q d hd => q ⟨d,hd⟩⟩

theorem regular_iff :
    letI := h.logic
    IsRegularσFrame S ↔ RegularFamily S := by
  let := h.logic
  have fin : (h.law μ fit e).IsFiniteValuation :=
    ⟨ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top _)⟩
  rw [regular_iff_clopen (h.strict μ fit e faith)]
  constructor
  · intro g x hx
    obtain ⟨c,eq⟩ := g ⟨x,hx⟩
    exact ⟨fun i => (c i).elt.val,fun i => ⟨(c i).elt.property,_,(c i).compl.property,
      IsCompl.of_eq (congrArg Subtype.val (c i).isCompl'.inf_eq_bot)
        (congrArg Subtype.val (c i).isCompl'.sup_eq_top)⟩,congrArg Subtype.val eq⟩
  intro g a
  obtain ⟨f,c,eq⟩ := g a a.property
  choose v hv k using fun i => (c i).2
  let b (i) : Clopen S := ⟨⟨f i,(c i).1⟩,⟨v i,hv i⟩,
    IsCompl.of_eq (Subtype.ext (k i).inf_eq_bot) (Subtype.ext (k i).sup_eq_top)⟩
  exact ⟨b,Subtype.ext eq⟩

theorem fitted_iff :
    letI := h.logic
    IsFitted S ↔ FittedFamily S := by
  let := h.logic
  rw [(h.presents μ fit e faith).iff_fitted]
  exact ⟨fun k x y sub => k x y fun v => sub _ v.property,
    fun k x y sub => k x y fun v hv => sub ⟨v,hv⟩⟩

end KernelFamily

theorem KernelFamily.of_iso {Y : Type*} [SigmaFrame Y] (e : SigmaSublocale Y ≃o L) :
    KernelFamily (Set.range (e ∘ openSub)) := by
  let o := e ∘ openSub
  have h : KernelPresentation o := KernelPresentation.of_iso e
  have le (a b : Y) : o a ≤ o b ↔ a ≤ b := e.le_iff_le.trans
    SigmaSublocale.openSub_le_openSub_iff
  have sup (a b : Y) : o (a ⊔ b) = o a ⊔ o b := by
    simp only [o, Function.comp_apply, SigmaSublocale.openSub_sup, OrderIso.map_sup]
  have join (f : ℕ → Y) : o (σSup f) = ⨆ i, o (f i) := by simpa using h.join ⊤ f
  change KernelFamily (Set.range o)
  refine ⟨⟨⊥,h.bot⟩,⟨⊤,h.top⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨_,h.inf a b⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨_,sup a b⟩
  · intro f mem
    choose g eq using mem
    exact ⟨_,(join g).trans (iSup_congr eq)⟩
  · intro f mem z
    choose g eq using mem
    simp_rw [← eq]
    rw [← join,h.join]
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,e.isCompl_iff.mp (openSub_isCompl_closedSub a)⟩
  · exact fun x y sub => h.detect x y fun a b =>
      sub _ (Set.mem_range_self a) _ (Set.mem_range_self b)
  rintro _ ⟨u,rfl⟩
  obtain ⟨z,k⟩ := h.clear (SigmaIdeal.principal u)
  refine ⟨z,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  rw [k]
  constructor
  · rintro q _ ⟨d,rfl⟩
    rw [← h.inf,← h.inf,le,le]
    exact q d
  intro q d
  have v := q _ (Set.mem_range_self d)
  rw [← h.inf,← h.inf,le,le] at v
  exact v

universe u

/-- In a lattice of regions of a fitted logic with a faithful finite
valuation, the order test recognizes every possible family of opens. -/
theorem kernel_family_iff {M : Type u} [CompleteLattice M]
    {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
    (fit : IsFitted X) (faith : Random.IsFaithful μ) (e : M ≃o SigmaSublocale X) (S : Set M) :
    KernelFamily S ↔ ∃ (Y : Type u) (_ : SigmaFrame Y) (g : SigmaSublocale Y ≃o M),
      Set.range (g ∘ openSub) = S := by
  constructor
  · intro h
    let := h.logic
    let p := h.presents μ fit e faith
    refine ⟨S,h.logic,p.iso,?_⟩
    rw [show ⇑p.iso ∘ openSub = (Subtype.val : S → M) from funext p.iso_open]
    exact Subtype.range_coe
  rintro ⟨Y,_,g,rfl⟩
  exact KernelFamily.of_iso g

end Observable

namespace CantorSpace.NullPieces
open Observable Order NoAlarm
local notation "B" => BoundedJoinIdeal Piece

theorem all_logics (S : Set B) :
    KernelFamily S ↔ ∃ (Y : Type) (_ : SigmaFrame Y) (g : SigmaSublocale Y ≃o B),
      Set.range (g ∘ openSub) = S :=
  kernel_family_iff random_fitted randomValuation_faithful reconstruction.symm S

end CantorSpace.NullPieces
