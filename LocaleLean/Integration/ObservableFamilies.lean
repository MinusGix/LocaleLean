/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservableClassification

/-! # A test on unlabeled families in the reconstruction

The input is just a subset of a complete lattice. The conditions mention
no named σ-frame, law, underlying points, or automorphisms. For the
bounded-join completion of the random null order they characterize the
whole orbit of the observable family.
-/

namespace Observable
open LocaleLean.Integration SigmaCompleteLattice
variable {L : Type*} [CompleteLattice L]

/-- An unlabeled family of observables with a countable clopen basis.
The complement of each basic test must also be in the proposed family. -/
structure IsFamily (S : Set L) : Prop where
  bot : ⊥ ∈ S
  top : ⊤ ∈ S
  inf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S
  sup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S
  join : ∀ f : ℕ → L, (∀ i, f i ∈ S) → (⨆ i, f i) ∈ S
  local_join : ∀ (f : ℕ → L), (∀ i, f i ∈ S) → ∀ z : L, z ⊓ (⨆ i, f i) = ⨆ i, z ⊓ f i
  basis : ∃ c : ℕ → L, (∀ i, c i ∈ S ∧ ∃ d ∈ S, IsCompl (c i) d) ∧
    ∀ a ∈ S, ∀ b ∈ S, (∀ i, c i ≤ a → c i ≤ b) → a ≤ b
  separate : ∀ y z : L, (∀ v ∈ S, y ≤ v → z ≤ v) → z ≤ y
  witness : ∀ u ∈ S, u ≠ ⊤ → ∃ z : L, z ≠ ⊥ ∧
    ∀ v ∈ S, (∀ a ∈ S, a ⊓ v ≤ u → a ≤ u) → z ≤ v

namespace IsFamily
variable {S : Set L} (h : IsFamily S)

/-- The proposed family carries its inherited σ-frame operations. -/
@[instance_reducible]
noncomputable def logic : SigmaFrame S where
  inf a b := ⟨_, h.inf _ a.property _ b.property⟩
  sup a b := ⟨_, h.sup _ a.property _ b.property⟩
  top := ⟨_, h.top⟩
  bot := ⟨_, h.bot⟩
  inf_le_left := fun _ _ => inf_le_left (α := L)
  inf_le_right := fun _ _ => inf_le_right (α := L)
  le_inf := fun _ _ _ f g => le_inf (α := L) f g
  le_sup_left := fun _ _ => le_sup_left (α := L)
  le_sup_right := fun _ _ => le_sup_right (α := L)
  sup_le := fun _ _ _ f g => sup_le (α := L) f g
  le_top := fun _ => le_top (α := L)
  bot_le := fun _ => bot_le (α := L)
  σSup f := ⟨_, h.join (fun i => (f i).val) fun i => (f i).property⟩
  le_σSup f i := le_iSup (fun j => (f j).val) i
  σSup_le _ _ hh := iSup_le (α := L) hh
  inf_σSup_le a f := (h.local_join (fun i => (f i).val) (fun i => (f i).property) a.val).le

theorem clopen_basis :
    letI := h.logic
    ∃ c : ℕ → Clopen S, ClopenCuts.Basis c := by
  let := h.logic
  obtain ⟨c, hc, basis⟩ := h.basis
  choose d hd comp using fun i => (hc i).2
  let b (i : ℕ) : Clopen S := ⟨⟨c i, (hc i).1⟩, ⟨d i, hd i⟩,
    IsCompl.of_eq (Subtype.ext (comp i).inf_eq_bot) (Subtype.ext (comp i).sup_eq_top)⟩
  exact ⟨b, fun a u => basis _ a.property _ u.property⟩

theorem countable :
    letI := h.logic
    SigmaFrame.HasCountableBasis S := by
  let := h.logic
  obtain ⟨c, hc⟩ := h.clopen_basis
  exact ⟨fun i => (c i).elt, hc⟩

theorem generated :
    letI := h.logic
    ClopenGenerated S := by
  classical
  let := h.logic
  obtain ⟨c, hc⟩ := h.clopen_basis
  intro a
  let b i := if (c i).elt ≤ a then c i else ⊥
  refine ⟨b, le_antisymm (σSup_le _ _ fun i => ?_) (hc _ _ fun i le => ?_)⟩
  · unfold b
    split
    · assumption
    exact bot_le (α := S)
  simpa only [b, ite_eq_left le] using le_σSup (fun j => (b j).elt) i

theorem presents :
    letI := h.logic
    Presentation (Subtype.val : S → L) := by
  let := h.logic
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun z f =>
    h.local_join (fun i => (f i).val) (fun i => (f i).property) z⟩,
    fun y z le => h.separate y z fun v hv => le ⟨v, hv⟩,
    (witnesses_iff h.countable.principalIdeals).mpr ?_⟩
  intro u ne
  obtain ⟨z, nz, sub⟩ := h.witness u u.property (fun e => ne (Subtype.ext e))
  exact ⟨z, nz, fun v hv => sub v v.property fun a ha => hv ⟨a, ha⟩⟩

end IsFamily

variable {X : Type*} [SigmaFrame X] {o : X → L}

theorem Presentation.family (h : Presentation o) (b : SigmaFrame.HasCountableBasis X)
    (gen : ClopenGenerated X) : IsFamily (Set.range o) := by
  have fit := Conditioning.fitted_of_clopens gen
  have le (a v : X) : o a ≤ o v ↔ a ≤ v := by
    rw [← h.iso_open fit, ← h.iso_open fit, OrderIso.le_iff_le]
    exact SigmaSublocale.openSub_le_openSub_iff
  have sup (a v : X) : o (a ⊔ v) = o a ⊔ o v := by
    rw [← h.iso_open fit, SigmaSublocale.openSub_sup, OrderIso.map_sup, h.iso_open, h.iso_open]
  have join (f : ℕ → X) : o (σSup f) = ⨆ i, o (f i) := by simpa using h.join ⊤ f
  refine ⟨⟨⊥, h.bot⟩, ⟨⊤, h.top⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨_, h.inf a v⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨_, sup a v⟩
  · intro f mem
    choose g e using mem
    exact ⟨σSup g, (join g).trans (iSup_congr e)⟩
  · intro f mem z
    choose g e using mem
    simp_rw [← e]
    rw [← join, h.join]
  · obtain ⟨c, hc⟩ := ClopenCuts.basis b gen
    refine ⟨fun i => o (c i).elt, fun i => ⟨Set.mem_range_self _,
      _, Set.mem_range_self (c i).compl, IsCompl.of_eq ?_ ?_⟩, ?_⟩
    · rw [← h.inf, (c i).isCompl'.inf_eq_bot, h.bot]
    · rw [← sup, (c i).isCompl'.sup_eq_top, h.top]
    rintro _ ⟨a, rfl⟩ _ ⟨v, rfl⟩ sub
    exact (le _ _).mpr (hc a v fun i hi => (le _ _).mp (sub i ((le _ _).mpr hi)))
  · exact fun y z sub => h.dense y z fun v => sub _ (Set.mem_range_self v)
  rintro _ ⟨u, rfl⟩ ne
  have nt : u ≠ ⊤ := fun e => ne (e.symm ▸ h.top)
  obtain ⟨z, nz, sub⟩ := (witnesses_iff b.principalIdeals).mp h.witness u nt
  refine ⟨z, nz, ?_⟩
  rintro _ ⟨v, rfl⟩ hv
  refine sub v fun a ha => (le a u).mp (hv _ (Set.mem_range_self a) ?_)
  rw [← h.inf]
  exact (le _ _).mpr ha

end Observable

namespace CantorSpace.NullPieces
open Observable Order NoAlarm
local notation "B" => BoundedJoinIdeal Piece

/-- Exact recognition without supplying a candidate σ-frame or labels. -/
theorem family_iff (S : Set B) :
    IsFamily S ↔ ∃ e : Piece ≃o Piece, PreservesMass e ∧
      BoundedJoinIdeal.congr e '' Set.range observed = S := by
  constructor
  · intro h
    let := h.logic
    obtain ⟨f, e, price, eq⟩ :=
      (classification h.countable h.generated _).mp h.presents.pieceTests
    refine ⟨e, price, ?_⟩
    rw [← Set.range_comp,
      show BoundedJoinIdeal.congr e ∘ observed = Subtype.val ∘ f from funext eq,
      f.surjective.range_comp]
    exact Subtype.range_coe
  rintro ⟨e, _, rfl⟩
  rw [← Set.range_comp, show BoundedJoinIdeal.congr e ∘ observed =
    ((extend e).trans reconstruction) ∘ SigmaSublocale.openSub from
      (funext (extend_observed e)).symm]
  exact (of_iso random_fitted _).family random_basis random_clopen_cover

theorem family_iff_unmeasured (S : Set B) :
    IsFamily S ↔ ∃ e : Piece ≃o Piece, BoundedJoinIdeal.congr e '' Set.range observed = S := by
  rw [family_iff]
  refine ⟨fun ⟨e, _, eq⟩ => ⟨e, eq⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact same_families e

end CantorSpace.NullPieces
