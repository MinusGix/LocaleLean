/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IndicatorReports

/-! # What a finite list of binary answers can certify

After adjoining any finite number of bits from the measured Boolean
hull, every cover still has a member whose old possibilities contain
all the possibilities of some nonempty old open. We can find such an
old open inside any prescribed nonempty old open.

In particular a common cover ruling out a tail of each of countably
many kinds of errors forces old patches with this property densely.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ι : Type v} (fit : IsFitted X)

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Fix the bits on a piece that meets every old subreport of a
possibly smaller open. A negative answer can require shrinking it. -/
private theorem fix_bits (faith : Random.IsFaithful μ) (S : ι → Clopen H)
    (U : X) (ne : U ≠ ⊥) (I : Set ι) (fin : I.Finite) :
    ∃ (V : X) (D : H), V ≤ U ∧ V ≠ ⊥ ∧
      (∀ B, B ≤ V → B ≠ ⊥ → J B ⊓ D ≠ ⊥) ∧
      ∀ i ∈ I, D ≤ (S i).elt ∨ D ≤ (S i).compl := by
  induction I, fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨U, ⊤, le_rfl, ne, fun B _ nz e => nz ?_, by simp⟩
    apply injective_of_faithful μ fit faith
    rwa [SigmaFrameHom.map_bot, ← inf_top_eq (J B)]
  | @insert i T _ _ ih =>
    obtain ⟨V, D, le, nv, dense, decide⟩ := ih
    have keep (E : H) (sub : E ≤ D) (ans : E ≤ (S i).elt ∨ E ≤ (S i).compl) :
        ∀ j ∈ insert i T, E ≤ (S j).elt ∨ E ≤ (S j).compl := by
      intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | h
      · exact ans
      exact (decide j h).imp sub.trans sub.trans
    by_cases hit : ∀ B, B ≤ V → B ≠ ⊥ → J B ⊓ (D ⊓ (S i).elt) ≠ ⊥
    · exact ⟨V, _, le, nv, hit, keep _ inf_le_left (.inl inf_le_right)⟩
    push Not at hit
    obtain ⟨A, sub, nz, off⟩ := hit
    refine ⟨A, D ⊓ (S i).compl, sub.trans le, nz, ?_, keep _ inf_le_left (.inr inf_le_right)⟩
    intro B hb nb z
    apply dense B (hb.trans sub) nb
    have empty : J B ⊓ (D ⊓ (S i).elt) = ⊥ :=
      bot_unique ((inf_le_inf_right _ ((J).monotone hb)).trans off.le)
    rw [← inf_top_eq (J B ⊓ D), ← (S i).isCompl'.sup_eq_top, inf_sup_left,
      inf_assoc, inf_assoc, empty, z, sup_bot_eq]

variable (s : ι → L¹ₗ μ)

/-- On a region fixing all displayed bits, every report agrees with an old one.
No finiteness of the family is needed once the region is given. -/
theorem report_on_piece (S : ι → Clopen H) (bit : ∀ i, price fit (s i) = (S i).χ)
    {D : H} (dec : ∀ i, D ≤ (S i).elt ∨ D ≤ (S i).compl) (A : Space fit s) :
    ∃ B : X, incl fit s A ⊓ D = J B ⊓ D := by
  suffices aux : ∀ a, Test fit s a → ∃ B : X, a ⊓ D = J B ⊓ D from aux _ A.property
  intro a h
  induction h with
  | old U => exact ⟨U, rfl⟩
  | read i W =>
    obtain ⟨E, he, side⟩ : ∃ E, D ≤ E ∧ (E = (S i).elt ∨ E = (S i).compl) := by
      rcases dec i with l | r
      · exact ⟨_, l, .inl rfl⟩
      · exact ⟨_, r, .inr rfl⟩
    obtain ⟨B, eq⟩ := char_slice J (S i) side W
    exact ⟨B, by rw [bit, ← inf_eq_right.mpr he, ← inf_assoc, eq, inf_assoc]⟩
  | @meet a b _ _ x y =>
    obtain ⟨U, e⟩ := x
    obtain ⟨V, d⟩ := y
    exact ⟨U ⊓ V, by rw [(J).map_inf, inf_inf_distrib_right a b, e, d, ← inf_inf_distrib_right]⟩
  | union _ _ x y =>
    obtain ⟨U, e⟩ := x
    obtain ⟨V, d⟩ := y
    exact ⟨U ⊔ V, by rw [(J).map_sup, inf_sup_right, e, d, ← inf_sup_right]⟩
  | join f _ ih =>
    choose U eq using ih
    exact ⟨σSup U, by rw [(J).map_σSup, SigmaFrame.σSup_inf_eq, funext eq,
      ← SigmaFrame.σSup_inf_eq]⟩

/-- For one member of the cover we can reflect *all* exclusions of old
opens to a nonempty old patch inside U. The answers may be arbitrary
Boolean events, even if neither side was originally open. -/
theorem finite_bits_patch [Finite ι] (faith : Random.IsFaithful μ)
    (bit : ∀ i, ∃ C : Clopen H, price fit (s i) = C.χ)
    {W : ℕ → Space fit s} (cover : σSup W = ⊤) {U : X} (ne : U ≠ ⊥) :
    ∃ (i : ℕ) (P : X), P ≤ U ∧ P ≠ ⊥ ∧
      ∀ A, base fit s A ⊓ W i = ⊥ → A ⊓ P = ⊥ := by
  choose S h using bit
  obtain ⟨V, D, le, nv, dense, dec⟩ := fix_bits fit faith S U ne Set.univ Set.finite_univ
  let K := incl fit s
  obtain ⟨i, hit⟩ : ∃ i, K (W i) ⊓ (J V ⊓ D) ≠ ⊥ := by
    by_contra! zero
    apply dense _ le_rfl nv
    have cov : σSup (fun i => K (W i)) = ⊤ := by rw [← K.map_σSup, cover, K.map_top]
    rw [← top_inf_eq (J V ⊓ D), ← cov, SigmaFrame.σSup_inf_eq]
    exact bot_unique (σSup_le _ _ fun i => (zero i).le)
  obtain ⟨B, eq⟩ := report_on_piece fit s S h (fun j => dec j (Set.mem_univ j)) (W i)
  have sub : J (B ⊓ V) ⊓ D = K (W i) ⊓ (J V ⊓ D) := by
    rw [(J).map_inf, inf_right_comm, ← eq, inf_right_comm, inf_assoc]
  refine ⟨i, B ⊓ V, inf_le_right.trans le, fun z => hit ?_, ?_⟩
  · rw [← sub, z, (J).map_bot, bot_inf_eq]
  intro A e
  by_contra nz
  apply dense _ (inf_le_right.trans inf_le_right) nz
  have z : J A ⊓ K (W i) = ⊥ := (congrArg K e).trans K.map_bot
  rw [(J).map_inf, inf_assoc, sub, ← inf_assoc, z, bot_inf_eq]

end
end LocaleLean.Integration.Conditioning
