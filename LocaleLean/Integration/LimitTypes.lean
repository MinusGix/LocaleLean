/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LimitCoin
import LocaleLean.Integration.NullMarks
import LocaleLean.Integration.IndependentRows

/-! # Maximal diversity of regular observable logics

Use the fixed presentation inside the fair-coin lattice. The set of
filters on the naturals has size 2^continuum, while the sublocale
lattice has only continuum many symmetries. Even forgetting all
labels and all prices leaves 2^continuum distinct regular logics.
-/

namespace CantorSpace.LimitCoin
open Cardinal Filter LimitOpens NullPieces SigmaSublocale
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "Codes" => Set (Set ℕ)

/-- Each isomorphism of logics transports the two families by one
symmetry of the fixed lattice of regions. -/
def transport {F G : Filter ℕ} (e : Logic F ≃o Logic G) : L ≃o L :=
  (presentation F).symm.trans (e.sublocales.trans (presentation G))

theorem agrees {F G : Filter ℕ} (e : Logic F ≃o Logic G) (z : L) :
    z ∈ opens F ↔ transport e z ∈ opens G := by
  obtain ⟨Z,rfl⟩ := (presentation F).surjective z
  rw [transport,OrderIso.trans_apply,OrderIso.symm_apply_apply,OrderIso.trans_apply]
  constructor
  · rintro ⟨a,eq⟩
    have h : openSub a = Z := (presentation F).injective eq
    exact ⟨e a,by rw [← h,OrderIso.sublocales_open]; rfl⟩
  rintro ⟨b,eq⟩
  obtain ⟨a,rfl⟩ := e.surjective b
  have h : openSub (e a) = e.sublocales Z := (presentation G).injective eq
  rw [← OrderIso.sublocales_open] at h
  exact ⟨a,congrArg (presentation F) (e.sublocales.injective h)⟩

private def similar (f : Codes → Filter ℕ) : Setoid Codes where
  r F G := Nonempty (Logic (f F) ≃o Logic (f G))
  iseqv := ⟨fun _ => ⟨OrderIso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

private theorem many {f : Codes → Filter ℕ} (k : Function.Injective f) :
    Nonempty (Codes ↪ Quotient (similar f)) := by
  classical
  obtain ⟨code,inj⟩ := symmetry_codes
  let q := @Quotient.mk _ (similar f)
  have rep (F : Codes) : Nonempty (Logic (f F) ≃o Logic (f (q F).out)) :=
    @Quotient.exact _ (similar f) _ _ (q F).out_eq.symm
  let e F := Classical.choice (rep F)
  let g (F : Codes) := (q F,code (transport (e F)))
  have ig : Function.Injective g := by
    intro F G eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have tr : transport (e F) = transport (e G) := inj b
    apply k
    apply opens_injective
    ext z
    rw [agrees (e F),agrees (e G),tr]
    exact Iff.of_eq (congrArg (fun p : Quotient (similar f) =>
      transport (e G) z ∈ opens (f p.out)) a)
  have le := Cardinal.mk_le_of_injective ig
  simp only [Cardinal.mk_prod,Cardinal.lift_id] at le
  have big : #(Set ℕ) < #Codes := by
    rw [Cardinal.mk_set (α := Set ℕ)]
    exact Cardinal.cantor _
  have lo : ℵ₀ ≤ #(Set ℕ) := Cardinal.mk_set_nat.symm ▸ Cardinal.aleph0_le_continuum
  exact (Cardinal.le_def _ _).mp ((le_max_iff.mp
    (le.trans (Cardinal.mul_le_max_of_aleph0_le_right lo))).resolve_right big.not_ge)

/-- Any full-sized set of distinct filters has a full-sized subfamily
of pairwise nonisomorphic logics. -/
theorem distinct_subfamily {f : Codes → Filter ℕ} (k : Function.Injective f) :
    ∃ g : Codes → Codes, ∀ a b, a ≠ b → ¬ Nonempty (Logic (f (g a)) ≃o Logic (f (g b))) := by
  obtain ⟨e⟩ := many k
  refine ⟨fun a => (e a).out,fun a b ne i => ?_⟩
  exact ne (e.injective ((e a).out_eq.symm.trans ((Quotient.sound i).trans (e b).out_eq)))

/-- The same measured lattice and the same null order. All the logics
are regular, none is countably based, and they are pairwise nonisomorphic.
All sit strictly inside the original family of observable opens. -/
theorem distinct_regular :
    ∃ f : Codes → Filter ℕ,
      (∀ a, IsRegularσFrame (Logic (f a)) ∧ ¬ SigmaFrame.HasCountableBasis (Logic (f a)) ∧
        opens (f a) ⊂ Set.range openSub ∧
        (∀ Z, randomValuation.outerSub (presentation (f a) Z) = (price (f a)).outerSub Z) ∧
        Nonempty (↥(price (f a)).nullPieces ≃o Piece)) ∧
      ∀ a b, a ≠ b → ¬ Nonempty (Logic (f a) ≃o Logic (f b)) := by
  obtain ⟨g,d⟩ := distinct_subfamily (spread_injective.comp Independent.injective)
  exact ⟨fun a => spread (Independent.system (g a)),fun a =>
    ⟨(regular_iff _).mpr (spread_free _),(counted _).not.mpr (spread_large _),
     proper (spread_neBot _),measured (spread_free _),same_null_order (spread_free _)⟩,d⟩

end
end CantorSpace.LimitCoin
