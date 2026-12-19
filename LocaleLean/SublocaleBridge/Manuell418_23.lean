/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SublocaleBridge
import LocaleLean.SigmaFrame.Lindelofification
import LocaleLean.SublocaleBridge.Lindelof
import Mathlib.Tactic.TFAE

/-!
# Manuell Lemma 4.18, implication 2 ⇒ 3

Stage (a) only: under hereditary Lindelöfness, a σ-frame congruence is closed
under arbitrary set-indexed joins. Stages (b, c) — constructing a `Sublocale`
from the congruence — are left as future work.
-/

universe u

open scoped SigmaSublocale

variable {α : Type u} [Order.Frame α]

/-- Image of `S : Set (α × α)` under first projection, with explicit result
type — avoids sSup ambiguity when `CompleteLattice (SigmaSublocale α)` is in
scope. -/
private def fstImg (S : Set (α × α)) : Set α := (fun p : α × α => p.1) '' S
private def sndImg (S : Set (α × α)) : Set α := (fun p : α × α => p.2) '' S

private theorem mem_fstImg_iff {S : Set (α × α)} {x : α} :
    x ∈ _root_.fstImg S ↔ ∃ p ∈ S, p.1 = x := by simp [fstImg]

private theorem mem_sndImg_iff {S : Set (α × α)} {y : α} :
    y ∈ _root_.sndImg S ↔ ∃ p ∈ S, p.2 = y := by simp [sndImg]

/-- **Stage (a).** Under hereditary Lindelöfness, a σ-frame congruence is
closed under arbitrary set-indexed joins. -/
theorem sigmaSublocale_sSup_rel_of_isHereditarilyLindelof
    (hHL : Frame.IsHereditarilyLindelof α) (Y : SigmaSublocale α)
    (S : Set (α × α)) (hS : ∀ p ∈ S, Y.rel p.1 p.2) :
    Y.rel (sSup (_root_.fstImg S)) (sSup (_root_.sndImg S)) := by
  have hLelem := isHereditarilyLindelof_iff_forall_isLindelofElem.mp hHL
  set A : α := sSup (_root_.fstImg S)
  set B : α := sSup (_root_.sndImg S)
  obtain ⟨TA, hTAsub, hTAcnt, hTAcov⟩ := hLelem A (_root_.fstImg S) le_rfl
  obtain ⟨TB, hTBsub, hTBcnt, hTBcov⟩ := hLelem B (_root_.sndImg S) le_rfl
  classical
  -- Choose preimages in S for TA (via fst) and TB (via snd).
  have hpreA : ∀ x ∈ TA, ∃ p ∈ S, p.1 = x := fun x hx =>
    (mem_fstImg_iff.mp (hTAsub hx))
  have hpreB : ∀ y ∈ TB, ∃ p ∈ S, p.2 = y := fun y hy =>
    (mem_sndImg_iff.mp (hTBsub hy))
  choose φA hφAmem hφAeq using hpreA
  choose φB hφBmem hφBeq using hpreB
  -- Build countable S₀ ⊆ S covering both A and B.
  let SA : Set (α × α) := Set.range (fun p : {x // x ∈ TA} => φA p.1 p.2)
  let SB : Set (α × α) := Set.range (fun p : {y // y ∈ TB} => φB p.1 p.2)
  let S₀ : Set (α × α) := SA ∪ SB
  have hSA_sub : SA ⊆ S := by rintro p ⟨⟨x, hx⟩, rfl⟩; exact hφAmem x hx
  have hSB_sub : SB ⊆ S := by rintro p ⟨⟨y, hy⟩, rfl⟩; exact hφBmem y hy
  have hS₀_sub : S₀ ⊆ S := Set.union_subset hSA_sub hSB_sub
  have : Countable ↥TA := hTAcnt.to_subtype
  have : Countable ↥TB := hTBcnt.to_subtype
  have hSA_cnt : SA.Countable := Set.countable_range _
  have hSB_cnt : SB.Countable := Set.countable_range _
  have hS₀_cnt : S₀.Countable := hSA_cnt.union hSB_cnt
  -- Cover property for _root_.fstImg S₀ and _root_.sndImg S₀.
  have hA_le : A ≤ sSup (_root_.fstImg S₀) := by
    refine hTAcov.trans (sSup_le fun x hxTA => ?_)
    refine le_sSup (mem_fstImg_iff.mpr ⟨φA x hxTA, ?_, hφAeq x hxTA⟩)
    exact Or.inl ⟨⟨x, hxTA⟩, rfl⟩
  have hB_le : B ≤ sSup (_root_.sndImg S₀) := by
    refine hTBcov.trans (sSup_le fun y hyTB => ?_)
    refine le_sSup (mem_sndImg_iff.mpr ⟨φB y hyTB, ?_, hφBeq y hyTB⟩)
    exact Or.inr ⟨⟨y, hyTB⟩, rfl⟩
  have hA_ge : sSup (_root_.fstImg S₀) ≤ A :=
    sSup_le_sSup (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hS₀_sub hp, rfl⟩)
  have hB_ge : sSup (_root_.sndImg S₀) ≤ B :=
    sSup_le_sSup (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hS₀_sub hp, rfl⟩)
  have hA_eq : A = sSup (_root_.fstImg S₀) := le_antisymm hA_le hA_ge
  have hB_eq : B = sSup (_root_.sndImg S₀) := le_antisymm hB_le hB_ge
  -- Enumerate S₀.
  by_cases hS₀ne : S₀.Nonempty
  · obtain ⟨f, hf⟩ := hS₀_cnt.exists_surjective hS₀ne
    let fst : ℕ → α := fun n => (f n).val.1
    let snd : ℕ → α := fun n => (f n).val.2
    have hrel : ∀ n, Y.rel (fst n) (snd n) := fun n => hS _ (hS₀_sub (f n).2)
    have hσ := Y.σSup_congr hrel
    -- σSup fst = sSup (_root_.fstImg S₀) and similarly for snd.
    have hσfst : SigmaCompleteLattice.σSup fst = sSup (_root_.fstImg S₀) := by
      refine le_antisymm ?_ ?_
      · refine SigmaCompleteLattice.σSup_le fst _ fun n => ?_
        refine le_sSup (mem_fstImg_iff.mpr ⟨(f n).val, (f n).2, rfl⟩)
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨n, hn⟩ := hf ⟨p, hp⟩
        change p.1 ≤ SigmaCompleteLattice.σSup fst
        have : fst n = p.1 := by simp [fst, hn]
        rw [← this]; exact SigmaCompleteLattice.le_σSup fst n
    have hσsnd : SigmaCompleteLattice.σSup snd = sSup (_root_.sndImg S₀) := by
      refine le_antisymm ?_ ?_
      · refine SigmaCompleteLattice.σSup_le snd _ fun n => ?_
        refine le_sSup (mem_sndImg_iff.mpr ⟨(f n).val, (f n).2, rfl⟩)
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨n, hn⟩ := hf ⟨p, hp⟩
        change p.2 ≤ SigmaCompleteLattice.σSup snd
        have : snd n = p.2 := by simp [snd, hn]
        rw [← this]; exact SigmaCompleteLattice.le_σSup snd n
    have hA' : A = SigmaCompleteLattice.σSup fst := by rw [hA_eq, hσfst]
    have hB' : B = SigmaCompleteLattice.σSup snd := by rw [hB_eq, hσsnd]
    rw [hA', hB']; exact hσ
  · -- S₀ = ∅ ⟹ A = B = ⊥.
    rw [Set.not_nonempty_iff_eq_empty] at hS₀ne
    have hfst_empty : _root_.fstImg S₀ = ∅ := by
      rw [hS₀ne]; simp [fstImg]
    have hsnd_empty : _root_.sndImg S₀ = ∅ := by
      rw [hS₀ne]; simp [sndImg]
    have : A = ⊥ := by rw [hA_eq, hfst_empty, sSup_empty]
    have : B = ⊥ := by rw [hB_eq, hsnd_empty, sSup_empty]
    rw [‹A = ⊥›, ‹B = ⊥›]
    exact Y.refl ⊥

/-! ### Stage (b): Nucleus from a σ-congruence (under hereditary Lindelöf)

Given a σ-frame congruence `Y : SigmaSublocale α` and the hypothesis that `α`
is hereditarily Lindelöf, the map `x ↦ sSup {y | Y.rel y x}` is a nucleus. -/

/-- Workaround: a namespaced `sSup` that won't resolve to `SigmaSublocale.sSup`. -/
private noncomputable def frameSup (s : Set α) : α := SupSet.sSup s

private theorem le_frameSup {s : Set α} {x : α} (h : x ∈ s) : x ≤ frameSup s :=
  le_sSup h

private theorem frameSup_le {s : Set α} {a : α} (h : ∀ x ∈ s, x ≤ a) :
    frameSup s ≤ a := sSup_le h

/-- The canonical "top of the equivalence class" map. Used to build a nucleus
from a σ-frame congruence when `α` is hereditarily Lindelöf. -/
noncomputable def SigmaSublocale.toFn (Y : SigmaSublocale α) (x : α) : α :=
  frameSup ({y : α | Y.rel y x} : Set α)

theorem SigmaSublocale.toFn_rel_self (hHL : Frame.IsHereditarilyLindelof α)
    (Y : SigmaSublocale α) (x : α) : Y.rel (Y.toFn x) x := by
  have hstage := sigmaSublocale_sSup_rel_of_isHereditarilyLindelof hHL Y
    ((fun y : α => (y, x)) '' ({y | Y.rel y x} : Set α))
    (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hfst : _root_.fstImg ((fun y : α => (y, x)) '' ({y | Y.rel y x} : Set α))
      = ({y : α | Y.rel y x} : Set α) := by
    ext z
    simp only [fstImg, Set.mem_image, Set.mem_setOf_eq]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw,
           fun h => ⟨(z, x), ⟨z, h, rfl⟩, rfl⟩⟩
  have hsnd : _root_.sndImg ((fun y : α => (y, x)) '' ({y | Y.rel y x} : Set α))
      = ({x} : Set α) := by
    ext z
    simp only [sndImg, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, _, rfl⟩, rfl⟩; rfl
    · intro hz
      refine ⟨(x, x), ⟨x, Y.refl x, rfl⟩, ?_⟩
      exact hz.symm
  rw [hfst, hsnd, sSup_singleton] at hstage
  -- hstage : sSup {...} ≡ x ; goal is Y.toFn x ≡ x where Y.toFn x = frameSup {...} = sSup {...}
  exact hstage

theorem SigmaSublocale.le_toFn (Y : SigmaSublocale α) (x : α) : x ≤ Y.toFn x :=
  le_frameSup (Y.refl x)

theorem SigmaSublocale.toFn_mono (Y : SigmaSublocale α) : Monotone Y.toFn :=
  fun x x' hle => by
    refine frameSup_le fun y hy => ?_
    have : Y.rel (y ⊔ x') x' := by
      have h1 : Y.rel (y ⊔ x') (x ⊔ x') := Y.sup_congr hy (Y.refl x')
      rwa [sup_of_le_right hle] at h1
    exact le_sup_left.trans (le_frameSup this)

theorem SigmaSublocale.toFn_idem (hHL : Frame.IsHereditarilyLindelof α)
    (Y : SigmaSublocale α) (x : α) : Y.toFn (Y.toFn x) = Y.toFn x := by
  refine le_antisymm ?_ (Y.le_toFn _)
  refine frameSup_le fun y hy => ?_
  have hyx : Y.rel y x := Y.trans hy (Y.toFn_rel_self hHL x)
  exact le_frameSup hyx

theorem SigmaSublocale.toFn_inf (hHL : Frame.IsHereditarilyLindelof α)
    (Y : SigmaSublocale α) (x y : α) :
    Y.toFn (x ⊓ y) = Y.toFn x ⊓ Y.toFn y := by
  refine le_antisymm ?_ ?_
  · refine frameSup_le fun z hz => ?_
    -- hz : Y.rel z (x ⊓ y)
    refine le_inf ?_ ?_
    · have h1 : Y.rel (z ⊔ x) ((x ⊓ y) ⊔ x) := Y.sup_congr hz (Y.refl x)
      rw [sup_of_le_right (inf_le_left : x ⊓ y ≤ x)] at h1
      exact le_sup_left.trans (le_frameSup h1)
    · have h1 : Y.rel (z ⊔ y) ((x ⊓ y) ⊔ y) := Y.sup_congr hz (Y.refl y)
      rw [sup_of_le_right (inf_le_right : x ⊓ y ≤ y)] at h1
      exact le_sup_left.trans (le_frameSup h1)
  · have hr : Y.rel (Y.toFn x ⊓ Y.toFn y) (x ⊓ y) :=
      Y.inf_congr (Y.toFn_rel_self hHL x) (Y.toFn_rel_self hHL y)
    exact le_frameSup hr

/-- The nucleus built from a σ-congruence `Y` on a hereditarily Lindelöf frame. -/
noncomputable def SigmaSublocale.toNucleus_of_hL
    (hHL : Frame.IsHereditarilyLindelof α) (Y : SigmaSublocale α) : Nucleus α where
  toFun := Y.toFn
  map_inf' := Y.toFn_inf hHL
  idempotent' x := (Y.toFn_idem hHL x).le
  le_apply' := Y.le_toFn

@[simp] theorem SigmaSublocale.toNucleus_of_hL_apply
    (hHL : Frame.IsHereditarilyLindelof α) (Y : SigmaSublocale α) (x : α) :
    (Y.toNucleus_of_hL hHL) x = Y.toFn x := rfl

/-! ### Stage (c): the constructed sublocale recovers Y -/

/-- The σ-congruence induced by `Y.toNucleus_of_hL hHL` (via the Nucleus →
SigmaSublocale bridge) equals `Y`. -/
theorem SigmaSublocale.toSigmaSublocale_toNucleus_of_hL
    (hHL : Frame.IsHereditarilyLindelof α) (Y : SigmaSublocale α) :
    Nucleus.toSigmaSublocale (Y.toNucleus_of_hL hHL) = Y := by
  apply SigmaSublocale.ext
  intro a b
  -- rel on left: toFn a = toFn b.
  change Y.toFn a = Y.toFn b ↔ Y.rel a b
  constructor
  · intro heq
    -- Y.rel (Y.toFn a) a and Y.rel (Y.toFn b) b. Combined with toFn a = toFn b.
    have ha := Y.toFn_rel_self hHL a
    have hb := Y.toFn_rel_self hHL b
    -- a ≡ Y.toFn a = Y.toFn b ≡ b
    exact Y.trans (Y.symm ha) (heq ▸ hb)
  · intro hab
    -- If a ≡ b, then {y | y ≡ a} = {y | y ≡ b}.
    have hset : ({y : α | Y.rel y a} : Set α) = ({y : α | Y.rel y b} : Set α) := by
      ext y
      exact ⟨fun hya => Y.trans hya hab, fun hyb => Y.trans hyb (Y.symm hab)⟩
    change frameSup _ = frameSup _
    rw [hset]

/-- **Lemma 4.18, 2 ⇒ 3.** If `α` is hereditarily Lindelöf, every σ-frame
congruence is a frame congruence. -/
theorem isℂL_eq_ℂκL_of_isHereditarilyLindelof
    (hHL : Frame.IsHereditarilyLindelof α) : IsℂL_eq_ℂκL α := by
  intro Y
  refine ⟨(Y.toNucleus_of_hL hHL).toSublocale, ?_⟩
  -- Sublocale.toSigmaSublocale = Nucleus.toSigmaSublocale ∘ Sublocale.toNucleus
  -- And (nuc).toSublocale.toNucleus = nuc (via nucleusIsoSublocale).
  change Nucleus.toSigmaSublocale
      ((Y.toNucleus_of_hL hHL).toSublocale.toNucleus) = Y
  -- toNucleus (toSublocale n) = n
  have hround : (Y.toNucleus_of_hL hHL).toSublocale.toNucleus = Y.toNucleus_of_hL hHL := by
    -- nucleusIsoSublocale.symm_apply_apply
    exact (nucleusIsoSublocale (X := α)).symm_apply_apply (.toDual (Y.toNucleus_of_hL hHL))
  rw [hround]
  exact Y.toSigmaSublocale_toNucleus_of_hL hHL

/-! ### Lemma 4.18 TFAE -/

/-- **Manuell Lemma 4.18.** For a frame `α`, the following are equivalent:
1. `(Sublocale α)ᵒᵈ` is σ-Lindelöf.
2. `α` is hereditarily Lindelöf.
3. `IsℂL_eq_ℂκL α` (every σ-frame congruence is a frame congruence). -/
theorem Manuell_4_18_TFAE :
    List.TFAE [Frame.IsLindelof (Sublocale α)ᵒᵈ,
               Frame.IsHereditarilyLindelof α,
               IsℂL_eq_ℂκL α] := by
  tfae_have 1 → 2 := Sublocale.isHereditarilyLindelof_of_isLindelof_sublocale_dual
  tfae_have 2 → 3 := isℂL_eq_ℂκL_of_isHereditarilyLindelof
  tfae_have 3 → 1 := Sublocale.isLindelof_sublocale_dual_of_IsℂL_eq_ℂκL
  tfae_finish
