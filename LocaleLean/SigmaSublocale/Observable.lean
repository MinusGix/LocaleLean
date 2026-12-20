/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Selection
import LocaleLean.Congruence.Frame
import LocaleLean.Fitted
import LocaleLean.SigmaSublocale.Lindelof

/-! # Recognizing the observable opens of a fitted σ-frame

A candidate o : X → L is tested using just X and the order of L. The
relative join law gives a map from L to the sublocales of X. Meet density
gives injectivity, and simultaneous witnesses for relative dense opens
give surjectivity. Neither complementation nor injectivity of o needs to
be assumed.
-/

open SigmaCompleteLattice

namespace Observable
variable {X L : Type*} [SigmaFrame X] [CompleteLattice L]

/-- The countable join law is required after restriction to any region z. -/
structure LocalLaws (o : X → L) : Prop where
  bot : o ⊥ = ⊥
  top : o ⊤ = ⊤
  inf : ∀ a b, o (a ⊓ b) = o a ⊓ o b
  join : ∀ (z : L) (f : ℕ → X), z ⊓ o (σSup f) = ⨆ i, z ⊓ o (f i)

/-- Every element of L is determined by the observables above it. -/
def MeetDense (o : X → L) : Prop :=
  ∀ y z : L, (∀ u, y ≤ o u → z ≤ o u) → z ≤ y

/-- No nonzero test modulo I misses v. -/
def DenseMod (I : SigmaIdeal X) (v : X) : Prop :=
  ∀ a, a ⊓ v ∈ I → a ∈ I

/-- All dense tests modulo any proper σ-ideal have a common nonzero witness. -/
def Witnesses (o : X → L) : Prop :=
  ∀ I : SigmaIdeal X, ⊤ ∉ I → ∃ z : L, z ≠ ⊥ ∧ ∀ v, DenseMod I v → z ≤ o v

/-- Intrinsic test for a labeled family of observable opens. -/
structure Presentation (o : X → L) : Prop extends LocalLaws o where
  dense : MeetDense o
  witness : Witnesses o

variable {o : X → L}

/-- In the principal case the witness test quantifies over individual opens. -/
theorem witnesses_iff (principal : SigmaFrame.HasPrincipalIdeals X) :
    Witnesses o ↔ ∀ u : X, u ≠ ⊤ → ∃ z : L, z ≠ ⊥ ∧
      ∀ v : X, (∀ a : X, a ⊓ v ≤ u → a ≤ u) → z ≤ o v := by
  constructor
  · intro h u hu
    exact h (SigmaIdeal.principal u) (fun e => hu (top_unique e))
  intro h I proper
  obtain ⟨u, hu, max⟩ := principal I
  obtain ⟨z, ne, hz⟩ := h u (fun e => proper (e ▸ hu))
  exact ⟨z, ne, fun v hv => hz v fun a ha => max _ (hv a (I.down_closed ha hu))⟩

namespace LocalLaws
variable (h : LocalLaws o)

/-- Equality of observables after restriction to z is a σ-congruence. -/
def region (z : L) : SigmaSublocale X where
  rel a b := z ⊓ o a = z ⊓ o b
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} ha hb := by
    rw [h.inf, h.inf, ← inf_assoc, ha, inf_right_comm, hb, inf_right_comm, inf_assoc]
  σSup_congr {f g} e := by
    rw [h.join, h.join]
    exact iSup_congr e

theorem region_le_open (z : L) (v : X) :
    h.region z ≤ SigmaSublocale.openSub v ↔ z ≤ o v := by
  rw [SigmaSublocale.le_open_iff_top_rel]
  change z ⊓ o ⊤ = z ⊓ o v ↔ _
  rw [h.top, inf_top_eq, eq_comm, inf_eq_left]

theorem region_eq_bot (z : L) : h.region z = ⊥ ↔ z = ⊥ := by
  rw [← le_bot_iff, ← SigmaSublocale.openSub_bot, h.region_le_open, h.bot, le_bot_iff]

theorem mono : Monotone h.region := by
  intro y z le a b e
  change y ⊓ o a = y ⊓ o b
  change z ⊓ o a = z ⊓ o b at e
  rw [← inf_eq_left.mpr le, inf_assoc, inf_assoc, e]

theorem region_le_iff (dense : MeetDense o) (y z : L) :
    h.region y ≤ h.region z ↔ y ≤ z := by
  refine ⟨fun le => dense z y fun v hv => ?_, fun le => h.mono le⟩
  exact (h.region_le_open _ _).mp (le.trans ((h.region_le_open _ _).mpr hv))

/-- Given Y, intersect the candidate images of all its open neighborhoods. -/
def envelope (o : X → L) (Y : SigmaSublocale X) : L :=
  sInf (o '' {v | Y ≤ SigmaSublocale.openSub v})

theorem adjunction (fit : SigmaSublocale.IsFitted X) :
    GaloisConnection h.region (envelope o) := by
  intro z Y
  rw [SigmaSublocale.isFitted_le_iff fit]
  simp only [h.region_le_open]
  exact ⟨fun le => le_sInf (by rintro _ ⟨v, hv, rfl⟩; exact le _ hv),
    fun le v hv => le.trans (sInf_le (Set.mem_image_of_mem o hv))⟩

theorem injective_iff (fit : SigmaSublocale.IsFitted X) :
    Function.Injective h.region ↔ MeetDense o := by
  constructor
  · intro inj y z le
    have eq : envelope o (h.region y) = y := by
      apply inj
      exact le_antisymm ((h.adjunction fit).l_u_le _) (h.mono ((h.adjunction fit).le_u_l _))
    rw [← eq]
    exact le_sInf (by rintro _ ⟨v, hv, rfl⟩; exact le _ ((h.region_le_open _ _).mp hv))
  intro dense y z eq
  exact le_antisymm ((h.region_le_iff dense _ _).mp eq.le) ((h.region_le_iff dense _ _).mp eq.ge)

open SigmaSublocale in
/-- The witness condition says that the image hits every nonempty region. -/
theorem hits (fit : IsFitted X) (witness : Witnesses o)
    {Y : SigmaSublocale X} (ne : Y ≠ ⊥) : ∃ z, z ≠ ⊥ ∧ h.region z ≤ Y := by
  let I := belowClass Y ⊥
  have mem (a : X) : a ∈ I ↔ Y.rel ⊥ a := by
    change Y.rel ⊥ (⊥ ⊔ a) ↔ _
    rw [bot_sup_eq]
  have proper : ⊤ ∉ I := fun ht =>
    ne (bot_unique fun a b _ => Y.rel_of_rel_bot_top ((mem _).mp ht) a b)
  obtain ⟨z, nz, hz⟩ := witness I proper
  refine ⟨z, nz, fit Y _ fun v hv => (h.region_le_open _ _).mpr (hz v fun a ha => ?_)⟩
  have e : Y.rel (a ⊓ v) a := hv _ _ (show a ⊓ v ⊓ v = a ⊓ v by rw [inf_assoc, inf_idem])
  exact (mem _).mpr (Y.trans ((mem _).mp ha) e)

open SigmaSublocale in
theorem region_envelope (fit : IsFitted X) (witness : Witnesses o) (Y : SigmaSublocale X) :
    h.region (envelope o Y) = Y := by
  refine le_antisymm ((h.adjunction fit).l_u_le _) (fit _ Y fun u sub => ?_)
  by_contra miss
  have ne : Y ⊓ closedSub u ≠ ⊥ := fun e =>
    miss ((openSub_isCompl_closedSub u).le_left_iff.mpr (disjoint_iff.mpr e))
  obtain ⟨z, nz, hz⟩ := h.hits fit witness ne
  have le := (h.adjunction fit z Y).mp (hz.trans inf_le_left)
  apply nz
  apply (h.region_eq_bot _).mp
  exact bot_unique ((le_inf ((h.mono le).trans sub) (hz.trans inf_le_right)).trans
    (openSub_inf_closedSub_eq_bot u).le)

open SigmaSublocale in
theorem surjective_iff (fit : IsFitted X) : Function.Surjective h.region ↔ Witnesses o := by
  refine ⟨fun surj I proper => ?_, fun w Y => ⟨_, h.region_envelope fit w Y⟩⟩
  obtain ⟨z, eq⟩ := surj (clearCongr I)
  refine ⟨z, fun e => proper ((clearCongr_rel_bot I ⊤).mp ?_), fun v hv => ?_⟩
  · rw [← eq, (h.region_eq_bot _).mpr e]
    trivial
  rw [← h.region_le_open, eq, le_open_iff_top_rel]
  intro a
  simp only [top_inf_eq]
  exact ⟨fun ha => I.down_closed inf_le_right ha,
    fun ha => hv a (by rw [inf_comm]; exact ha)⟩

end LocalLaws

open SigmaSublocale (openSub IsFitted)

/-- Canonical local laws in the sublocale lattice. -/
theorem open_laws : LocalLaws (openSub : X → SigmaSublocale X) where
  bot := SigmaSublocale.openSub_bot
  top := SigmaSublocale.openSub_top
  inf := SigmaSublocale.openSub_inf
  join z f := by
    rw [SigmaSublocale.inf_openSub_σSup, SigmaSublocale.iSup_eq_sSup]
    rfl

theorem LocalLaws.comp {Y : Type*} [SigmaFrame Y] (h : LocalLaws o) (g : Y →σ X) :
    LocalLaws (o ∘ g) where
  bot := by simp [g.map_bot, h.bot]
  top := by simp [g.map_top, h.top]
  inf _ _ := by simp [g.map_inf, h.inf]
  join _ _ := by simp only [Function.comp_apply, g.map_σSup, h.join]

theorem LocalLaws.transport {M : Type*} [CompleteLattice M] (h : LocalLaws o) (e : L ≃o M) :
    LocalLaws (e ∘ o) where
  bot := by simp [h.bot]
  top := by simp [h.top]
  inf _ _ := by simp [h.inf]
  join z f := by
    obtain ⟨y, rfl⟩ := e.surjective z
    simp only [Function.comp_apply, ← e.map_inf, h.join, e.map_iSup]

theorem of_iso (fit : IsFitted X) (e : SigmaSublocale X ≃o L) :
    Presentation (e ∘ openSub) := by
  let h := open_laws.transport e
  have eq (z : L) : h.region z = e.symm z := by
    refine (SigmaSublocale.isFitted_eq_iff fit _ _).mpr fun v => ?_
    rw [h.region_le_open, e.symm_apply_le]
    rfl
  refine ⟨h, (h.injective_iff fit).mp ?_, (h.surjective_iff fit).mp ?_⟩
  · rw [show h.region = e.symm from funext eq]
    exact e.symm.injective
  rw [show h.region = e.symm from funext eq]
  exact e.symm.surjective

namespace Presentation
variable (h : Presentation o) (fit : IsFitted X)

/-- The extension is explicitly the meet of all candidate neighborhoods. -/
noncomputable def iso : SigmaSublocale X ≃o L where
  toFun := LocalLaws.envelope o
  invFun := h.region
  left_inv := h.region_envelope fit h.witness
  right_inv z := (h.injective_iff fit).mpr h.dense (h.region_envelope fit h.witness (h.region z))
  map_rel_iff' := by
    intro Y Z
    change LocalLaws.envelope o Y ≤ LocalLaws.envelope o Z ↔ Y ≤ Z
    rw [← h.region_le_iff h.dense, h.region_envelope fit h.witness,
      h.region_envelope fit h.witness]

@[simp] theorem iso_open (u : X) : h.iso fit (openSub u) = o u := by
  apply le_antisymm
  · exact (h.region_le_open _ _).mp ((h.iso fit).symm_apply_apply (openSub u)).le
  exact (h.iso fit).symm_apply_le.mp ((h.region_le_open _ _).mpr le_rfl)

end Presentation

/-- Two such extensions which agree on observables agree everywhere. -/
theorem iso_ext (fit : IsFitted X) {e f : SigmaSublocale X ≃o L}
    (eq : ∀ u, e (openSub u) = f (openSub u)) : e = f := by
  have inverse (z : L) : e.symm z = f.symm z := by
    apply (SigmaSublocale.isFitted_eq_iff fit _ _).mpr
    intro u
    rw [e.symm_apply_le, f.symm_apply_le, eq]
  apply OrderIso.ext
  funext Y
  exact f.symm.injective (by rw [← inverse, e.symm_apply_apply, f.symm_apply_apply])

/-- Exact recognition theorem, with no ambient sublocale operations
on the side of the candidate test. -/
theorem presentation_iff (fit : IsFitted X) :
    Presentation o ↔ ∃! e : SigmaSublocale X ≃o L, ∀ u, e (openSub u) = o u := by
  constructor
  · exact fun h => ⟨h.iso fit, h.iso_open fit, fun e he =>
      iso_ext fit fun u => (he u).trans (h.iso_open fit u).symm⟩
  rintro ⟨e, he, _⟩
  rw [show o = e ∘ openSub from (funext he).symm]
  exact of_iso fit e

end Observable
