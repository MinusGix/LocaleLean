/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.GeneralizedClosed

/-!
# Manuell §2.6 — Dense congruences and clear congruences

A σ-sublocale `Y` is **dense** if the only element it identifies with `⊥` is `⊥`
itself — equivalently, the quotient `σ`-frame homomorphism `L → L/Y` is dense
(sends `⊥` to `⊥` only).

The largest dense congruence in Manuell's order corresponds (under our dual
ordering) to the *smallest* dense σ-sublocale, `densestSub`. We construct it via
the explicit description:
    `densestSub.rel a b ↔ ∀ x, a ⊓ x = ⊥ ↔ b ⊓ x = ⊥`

Manuell also defines **clear congruences** `∂_I` (Cor 2.36): these are the
largest congruences dense in `∇̃_I` for a σ-ideal `I`. Explicitly:
    `clearCongr I .rel a b ↔ ∀ x, a ⊓ x ∈ I ↔ b ⊓ x ∈ I`

TODO: generalize to κ-frames; prove `densestSub` is the *smallest* dense
sublocale (corresponds to Manuell Lemma 2.35's maximality).
-/

open SigmaSublocale

variable {α : Type*} [SigmaFrame α]

/-! ### σ-frame helpers -/

/-- `σSup f = ⊥ ↔ ∀ i, f i = ⊥`: a σ-sup is bottom iff every term is bottom. -/
theorem densest_σSup_eq_bot {f : ℕ → α} :
    SigmaCompleteLattice.σSup f = ⊥ ↔ ∀ i, f i = ⊥ := by
  refine ⟨fun h i => le_bot_iff.mp (h ▸ SigmaCompleteLattice.le_σSup f i), fun h => ?_⟩
  exact le_bot_iff.mp (SigmaCompleteLattice.σSup_le f ⊥ (fun i => (h i).le))

/-- `σSup f ∈ I ↔ ∀ i, f i ∈ I` for a σ-ideal `I`. -/
theorem SigmaIdeal.σSup_mem_iff (I : SigmaIdeal α) (f : ℕ → α) :
    SigmaCompleteLattice.σSup f ∈ I ↔ ∀ i, f i ∈ I :=
  ⟨fun h i => I.down_closed (SigmaCompleteLattice.le_σSup f i) h, I.σSup_mem f⟩

/-! ### Dense σ-sublocales -/

/-- A σ-sublocale `Y` is *dense* if only `⊥` is identified with `⊥`. -/
def IsDense (Y : SigmaSublocale α) : Prop := ∀ a, Y.rel ⊥ a → a = ⊥

theorem IsDense.eq_bot {Y : SigmaSublocale α} (hY : IsDense Y) {a : α}
    (h : Y.rel ⊥ a) : a = ⊥ := hY a h

theorem isDense_top : IsDense (⊤ : SigmaSublocale α) := fun _ h => h.symm

/-- Density is preserved by passing to a finer sublocale (larger in Simpson order,
fewer identifications). -/
theorem IsDense.mono {Y Z : SigmaSublocale α} (hYZ : Y ≤ Z) (hY : IsDense Y) :
    IsDense Z := fun _ h => hY _ (hYZ _ _ h)

/-! ### Largest dense congruence `𝔇_L` (= smallest dense sublocale) -/

/-- The σ-sublocale `densestSub`: Manuell's largest dense congruence `𝔇_L`,
given explicitly by `a ≡ b` iff `a` and `b` annihilate exactly the same
elements.  In our sublocale order this is the *smallest* dense sublocale. -/
def densestSub : SigmaSublocale α where
  rel a b := ∀ x, a ⊓ x = ⊥ ↔ b ⊓ x = ⊥
  equiv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h x => (h x).symm
      trans := fun h₁ h₂ x => (h₁ x).trans (h₂ x) }
  inf_congr := by
    intro a a' b b' ha hb x
    -- (a ⊓ b) ⊓ x = ⊥ ↔ a ⊓ (b ⊓ x) = ⊥ ↔ a' ⊓ (b ⊓ x) = ⊥
    have e1 : (a ⊓ b) ⊓ x = a ⊓ (b ⊓ x) := inf_assoc a b x
    have e2 : (a' ⊓ b') ⊓ x = b' ⊓ (a' ⊓ x) := by rw [inf_comm a' b', inf_assoc]
    have e3 : a' ⊓ (b ⊓ x) = b ⊓ (a' ⊓ x) := inf_left_comm a' b x
    rw [e1, e2, ha (b ⊓ x), e3, hb (a' ⊓ x)]
  σSup_congr := by
    intro f g h x
    rw [SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq,
        densest_σSup_eq_bot, densest_σSup_eq_bot]
    exact forall_congr' (fun i => h i x)

/-- The defining relation of `densestSub`. -/
@[simp] theorem densestSub_rel (a b : α) :
    densestSub.rel a b ↔ ∀ x, a ⊓ x = ⊥ ↔ b ⊓ x = ⊥ := Iff.rfl

/-- `densestSub` is dense. -/
theorem densestSub_isDense : IsDense (densestSub : SigmaSublocale α) := by
  intro a h
  -- h : ∀ x, ⊥ ⊓ x = ⊥ ↔ a ⊓ x = ⊥.  At x = a: ⊥ ⊓ a = ⊥, so a ⊓ a = ⊥, i.e., a = ⊥.
  have := (h a).mp (by simp)
  simpa using this

/-- Every dense sublocale refines (is ≤) `densestSub` in the sublocale order —
i.e., `densestSub` is the smallest dense σ-sublocale. -/
theorem le_densestSub {Y : SigmaSublocale α} (hY : IsDense Y) :
    densestSub ≤ Y := by
  intro a b hab x
  -- From hab and Y.refl x: Y.rel (a ⊓ x) (b ⊓ x).
  have hinf : Y.rel (a ⊓ x) (b ⊓ x) := Y.inf_congr hab (Y.refl x)
  refine ⟨fun hax => ?_, fun hbx => ?_⟩
  · -- From hinf and hax: Y.rel ⊥ (b ⊓ x); density gives b ⊓ x = ⊥.
    exact hY _ (hax ▸ hinf)
  · -- Symmetric.
    exact (hY _ (hbx ▸ Y.symm hinf)).symm ▸ rfl

/-! ### Clear congruences `∂_I` (Manuell Cor 2.36, Def 2.38) -/

/-- For a σ-ideal `I`, the clear congruence `∂_I` identifies `a` and `b` when
they meet `I` in exactly the same elements:
    `a ⊓ x ∈ I ↔ b ⊓ x ∈ I` for all `x ∈ L`.
This generalises `densestSub`, which is the case `I = ⊥` (the ideal `{⊥}`). -/
def clearCongr (I : SigmaIdeal α) : SigmaSublocale α where
  rel a b := ∀ x, a ⊓ x ∈ I ↔ b ⊓ x ∈ I
  equiv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h x => (h x).symm
      trans := fun h₁ h₂ x => (h₁ x).trans (h₂ x) }
  inf_congr := by
    intro a a' b b' ha hb x
    have e1 : (a ⊓ b) ⊓ x = a ⊓ (b ⊓ x) := inf_assoc a b x
    have e2 : (a' ⊓ b') ⊓ x = b' ⊓ (a' ⊓ x) := by rw [inf_comm a' b', inf_assoc]
    have e3 : a' ⊓ (b ⊓ x) = b ⊓ (a' ⊓ x) := inf_left_comm a' b x
    rw [e1, e2, ha (b ⊓ x), e3, hb (a' ⊓ x)]
  σSup_congr := by
    intro f g h x
    rw [SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq,
        I.σSup_mem_iff, I.σSup_mem_iff]
    exact forall_congr' (fun i => h i x)

@[simp] theorem clearCongr_rel (I : SigmaIdeal α) (a b : α) :
    (clearCongr I).rel a b ↔ ∀ x, a ⊓ x ∈ I ↔ b ⊓ x ∈ I := Iff.rfl

/-- `clearCongr` of the bottom ideal `{⊥}` is `densestSub`. -/
theorem clearCongr_bot : clearCongr (⊥ : SigmaIdeal α) = densestSub := by
  apply SigmaSublocale.ext
  intro a b
  simp [clearCongr_rel, densestSub_rel, SigmaIdeal.mem_bot]

/-- Identifying `⊥` via `clearCongr I` picks out exactly the elements of `I`. -/
@[simp] theorem clearCongr_rel_bot (I : SigmaIdeal α) (a : α) :
    (clearCongr I).rel ⊥ a ↔ a ∈ I := by
  simp only [clearCongr_rel]
  refine ⟨fun h => ?_, fun ha x => ?_⟩
  · have := (h ⊤).mp (by simpa using I.bot_mem')
    simpa using this
  · refine ⟨fun _ => I.down_closed inf_le_left ha, fun _ => ?_⟩
    simpa using I.bot_mem'

/-- **Manuell Cor 2.36 / direction 1:** `clearCongr I` refines `generalizedClosed I`
in Manuell's congruence order (i.e., `∇̃_I ≤ ∂_I`); in our sublocale order this
reads `clearCongr I ≤ generalizedClosed I`. -/
theorem clearCongr_le_generalizedClosed (I : SigmaIdeal α) :
    clearCongr I ≤ generalizedClosed I := by
  intro a b hab
  rw [generalizedClosed_rel] at hab
  obtain ⟨c, hc, habc⟩ := hab
  intro x
  -- (a ⊔ c) ⊓ x = (b ⊔ c) ⊓ x, distribute, isolate (c ⊓ x) ∈ I.
  have hcx : c ⊓ x ∈ I := I.down_closed inf_le_left hc
  have key : (a ⊓ x) ⊔ (c ⊓ x) = (b ⊓ x) ⊔ (c ⊓ x) := by
    rw [← inf_sup_right, ← inf_sup_right, habc]
  constructor
  · intro haxI
    have : (b ⊓ x) ⊔ (c ⊓ x) ∈ I := key ▸ I.sup_mem haxI hcx
    exact I.down_closed le_sup_left this
  · intro hbxI
    have : (a ⊓ x) ⊔ (c ⊓ x) ∈ I := key ▸ I.sup_mem hbxI hcx
    exact I.down_closed le_sup_left this

/-- **Maximality of `clearCongr I`.** Any σ-sublocale `Y` whose identifications
preserve `I`-membership under meets with arbitrary elements satisfies
`clearCongr I ≤ Y` in our sublocale order — equivalently, `Y`'s congruence is
contained in `∂_I` in Manuell's order. -/
theorem clearCongr_le_of_meet_iff {Y : SigmaSublocale α} {I : SigmaIdeal α}
    (h : ∀ a b, Y.rel a b → ∀ x, a ⊓ x ∈ I ↔ b ⊓ x ∈ I) :
    clearCongr I ≤ Y := by
  intro a b hYab
  exact h a b hYab

/-- `clearCongr I` is *I-dense*: its identifications with `⊥` land exactly in
`I`.  This is the direct analogue of `densestSub_isDense` (the case `I = ⊥`). -/
theorem clearCongr_isIDense (I : SigmaIdeal α) :
    ∀ a, (clearCongr I).rel ⊥ a → a ∈ I :=
  fun a h => (clearCongr_rel_bot I a).mp h
