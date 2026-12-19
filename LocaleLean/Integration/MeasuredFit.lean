/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkedOpens

/-! # Testing fittedness by inequalities between reports

The relative separation criterion is necessary for any fitted σ-frame.
A faithful valuation supplies the countable join needed for the converse.
-/

namespace LocaleLean.Integration.Conditioning
open SigmaCompleteLattice SigmaSublocale
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}

/-- A nonempty family closed under countable joins attains its greatest
element. The valuation replaces an arbitrary join by a countable one. -/
theorem greatest_of_σSup (hμ : Random.IsFaithful μ) (P : X → Prop)
    (ne : ∃ U, P U) (join : ∀ f : ℕ → X, (∀ n, P (f n)) → P (σSup f)) :
    ∃ U, P U ∧ ∀ V, P V → V ≤ U := by
  let S := {r | ∃ U, P U ∧ μ U = r}
  obtain ⟨W, hw⟩ := ne
  have ne' : S.Nonempty := ⟨_, W, hw, rfl⟩
  obtain ⟨r, _, lim, hr⟩ := exists_seq_tendsto_sSup ne' (OrderTop.bddAbove S)
  choose f hf he using hr
  have bound : sSup S ≤ μ (σSup f) := by
    apply le_of_tendsto' lim
    intro n
    rw [← he n]
    exact μ.mono (le_σSup f n)
  have h := join f hf
  refine ⟨_, h, fun V hv => ?_⟩
  have hp : P (σSup f ⊔ V) := by
    rw [sup_eq_σSup]
    apply join
    rintro (_ | _)
    · exact h
    · exact hv
  have le : μ (σSup f ⊔ V) ≤ sSup S := le_sSup ⟨_, hp, rfl⟩
  exact (le_sup_right : V ≤ σSup f ⊔ V).trans
    (hμ _ _ le_sup_left (le_antisymm (μ.mono le_sup_left) (le.trans bound))).ge

/-- A faithful σ-valuation supplies the countable subcover property.
Apply maximality to all countable joins from S, allowing bottom as padding. -/
theorem countable_join (hμ : Random.IsFaithful μ) (S : Set X) :
    ∃ f : ℕ → X, (∀ n, f n ∈ S ∨ f n = ⊥) ∧ ∀ x ∈ S, x ≤ σSup f := by
  let P := fun x => ∃ f : ℕ → X, (∀ n, f n ∈ S ∨ f n = ⊥) ∧ σSup f = x
  have join (g : ℕ → X) (hg : ∀ i, P (g i)) : P (σSup g) := by
    choose f hf eq using hg
    let a (n : ℕ) := f n.unpair.1 n.unpair.2
    refine ⟨a, fun n => hf _ _, le_antisymm (σSup_le _ _ fun n => ?_)
      (σSup_le _ _ fun i => ?_)⟩
    · exact (le_σSup (f n.unpair.1) n.unpair.2).trans
        ((eq _).le.trans (le_σSup g _))
    rw [← eq i]
    apply σSup_le
    intro j
    simpa only [a, Nat.unpair_pair] using le_σSup a (Nat.pair i j)
  obtain ⟨_, ⟨f, hf, rfl⟩, max⟩ := greatest_of_σSup hμ P
    ⟨⊥, fun _ => ⊥, fun _ => .inr rfl, σSup_const _⟩ join
  exact ⟨f, hf, fun x hx => max x ⟨fun _ => x, fun _ => .inl hx, σSup_const _⟩⟩

@[instance_reducible]
noncomputable def subcover (hμ : Random.IsFaithful μ) : CountableSubcoverProperty X where
  subcover S := (countable_join hμ S).choose
  subcover_mem_or_bot S := (countable_join hμ S).choose_spec.1
  le_σSup_subcover S := (countable_join hμ S).choose_spec.2

/-- Whenever A escapes B, cover the outside of A by C and find a test D
still possible outside B which misses C there. -/
def Separates (X : Type u) [SigmaFrame X] : Prop :=
  ∀ A B : X, ¬ A ≤ B → ∃ C D, A ⊔ C = ⊤ ∧ ¬ D ≤ B ∧ D ⊓ C ≤ B

/-- Two reports agree when they have the same disjoint tests relative to B. -/
private def relative (B : X) : SigmaSublocale X where
  rel a b := ∀ d, d ⊓ a ≤ B ↔ d ⊓ b ≤ B
  equiv := ⟨fun _ _ => Iff.rfl, fun h d => (h d).symm, fun h k d => (h d).trans (k d)⟩
  inf_congr {a a' b b'} h k d := by
    rw [← inf_assoc, k, inf_right_comm, h, inf_right_comm, inf_assoc]
  σSup_congr {f g} h d := by
    rw [SigmaFrame.inf_σSup_eq, SigmaFrame.inf_σSup_eq, σSup_le_iff, σSup_le_iff]
    exact forall_congr' fun n => h n d

theorem separates_of_fitted (fit : IsFitted X) : Separates X := by
  intro A B bad
  by_contra none
  have le : relative B ≤ closedSub A := by
    apply fit
    intro C hc
    have ht := closedSub_le_openSub_iff.mp hc
    have test (d : X) : d ⊓ C ≤ B ↔ d ≤ B :=
      ⟨fun h => by_contra fun hd => none ⟨C, d, (sup_comm _ _).trans ht, hd, h⟩,
       fun h => inf_le_left.trans h⟩
    intro a b e d
    change a ⊓ C = b ⊓ C at e
    rw [← test (d ⊓ a), ← test (d ⊓ b), inf_assoc, e, inf_assoc]
  have h := le A ⊥ (show A ⊔ A = ⊥ ⊔ A by simp) ⊤
  exact bad (by simpa using h)

theorem fitted_of_separates (hμ : Random.IsFaithful μ) (sep : Separates X) : IsFitted X := by
  apply isFitted_of_closedSub_eq_sInf
  intro A
  apply le_antisymm
  · apply SigmaSublocale.le_sInf
    rintro _ ⟨_, h, rfl⟩
    exact h
  let Z := SigmaSublocale.sInf {W | ∃ U, closedSub A ≤ openSub U ∧ W = openSub U}
  obtain ⟨B, hb, max⟩ := greatest_of_σSup hμ (fun U => Z.rel U ⊥) ⟨_, Z.refl ⊥⟩
    (fun f hf => by simpa only [σSup_const] using Z.σSup_congr (g := fun _ => ⊥) hf)
  have ab : A ≤ B := by
    by_contra bad
    obtain ⟨C, D, ht, hd, hdc⟩ := sep A B bad
    have zc : Z ≤ openSub C :=
      SigmaSublocale.sInf_le ⟨C, closedSub_le_openSub_iff.mpr ((sup_comm _ _).trans ht), rfl⟩
    apply hd
    apply max
    apply Z.trans (b := D ⊓ C) (zc _ _ (show D ⊓ C = (D ⊓ C) ⊓ C by
      rw [inf_assoc, inf_idem]))
    simpa only [inf_eq_left.mpr hdc, inf_bot_eq] using Z.inf_congr (Z.refl (D ⊓ C)) hb
  have ha : Z.rel A ⊥ := by
    simpa only [inf_eq_left.mpr ab, inf_bot_eq] using Z.inf_congr (Z.refl A) hb
  intro a b e
  change a ⊔ A = b ⊔ A at e
  have r (U) : Z.rel (U ⊔ A) U := by
    simpa only [sup_bot_eq] using Z.sup_congr (Z.refl U) ha
  exact Z.trans (Z.symm (r a)) (e.symm ▸ r b)

end LocaleLean.Integration.Conditioning
