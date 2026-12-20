/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StableCodes
import LocaleLean.Integration.CountableDecisions
import LocaleLean.Integration.GeneratedFamilies
import LocaleLean.Integration.NullMarks
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # The maximal number of input orders

Between the least lower σ-ideal with full join and the order omitting
all countable regular intersections there is room for a powerset of
size 2^(2^continuum). Even up to abstract order isomorphism the number
of such orders is the largest possible.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration NoAlarm Toggle Order
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
local notation "Ω" => (ℕ → Bool)
local notation "R" => Set ℕ
open CountableDecisions SigmaValuation.RegularAvoidance
local notation "Families" => Set (Set R)

def label (F : Set R) : L := code (answers F)

def system (A : Families) := extendCovered label A

theorem system_contains (A) : ContainsCoverElements (system A) :=
  extendCovered.contains _ _

theorem system_closed (A) (S : Set L) (s : S ⊆ system A) (c : S.Countable) :
    SupSet.sSup S ∈ system A := extendCovered.closed _ _ _ s c

theorem system_small (A) : system A ⊆ withoutMeets ℕ L :=
  extendCovered.least _ _
    (level_cover randomValuation_faithful random_clopen_cover no_atoms random_basis .countable)
    (withoutMeets_closed randomValuation_faithful random_clopen_cover random_basis ℕ)
    (fun _ _ => withoutMeets_lower _ _ (code_small _) universal_without)

theorem system_full (A) : SupSet.sSup (system A) = ⊤ :=
  extendCovered.full _ _ random_basis.generated

def recover (A) : L ≃o BoundedJoinIdeal (system A) :=
  (extendCovered.presentation label A random_basis.generated).ideals

theorem recover_apply (A) (Y : L) (p : system A) :
    p ∈ (recover A Y).val ↔ p.val ≤ Y := Iff.rfl

theorem label_mem (A : Families) (F : Set R) : label F ∈ system A ↔ F ∈ A := by
  refine ⟨?_,extendCovered.generator _ _⟩
  rintro ⟨K,h,S,s,c,l⟩
  have t : SupSet.sSup (label '' S) ≤ code (⋃ G ∈ S, answers G) := by
    apply _root_.sSup_le
    rintro _ ⟨G,m,rfl⟩
    exact code_mono (fun _ a => Set.mem_iUnion₂_of_mem m a)
  exact s ((detects F c).mp (compare h (l.trans (sup_le_sup le_rfl t))))

theorem system_le (A B : Families) : system A ≤ system B ↔ A ≤ B :=
  ⟨fun h _ a => (label_mem _ _).mp (h ((label_mem _ _).mpr a)), fun s => extendCovered.mono label s⟩

def systems : Families ↪o Set L := OrderEmbedding.ofMapLEIff system system_le

open Cardinal

private def similar : Setoid Families where
  r A B := Nonempty (system A ≃o system B)
  iseqv := ⟨fun _ => ⟨OrderIso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

private theorem many : Nonempty (Families ↪ Quotient similar) := by
  classical
  obtain ⟨f,inj⟩ := symmetry_codes
  let q := @Quotient.mk _ similar
  have rep (A : Families) : ∃ e : L ≃o L, ∀ x, x ∈ system A ↔ e x ∈ system (q A).out :=
    (ContainsCoverElements.orbit random_basis.generated random_basis.generated
      (system_contains A) (system_contains _)).mp
      (@Quotient.exact _ similar _ _ (q A).out_eq.symm)
  choose e k using rep
  let g (A : Families) := (q A,f (e A))
  have i : Function.Injective g := by
    intro A B eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply systems.injective
    change system A = system B
    ext z
    rw [k A,k B,inj b,a]
  have l := Cardinal.mk_le_of_injective i
  simp only [Cardinal.mk_prod,Cardinal.lift_id] at l
  have b : #R < #Families := by
    rw [Cardinal.mk_set (α := Set R),Cardinal.mk_set (α := R)]
    exact (Cardinal.cantor _).trans (Cardinal.cantor _)
  exact (Cardinal.le_def _ _).mp ((le_max_iff.mp (l.trans
    (Cardinal.mul_le_max_of_aleph0_le_right (Cardinal.aleph0_le_mk R)))).resolve_right b.not_ge)

/-- Pairwise nonisomorphic lower σ-ideals, all presenting this lattice. -/
theorem distinct_subfamily :
    ∃ a : Families → Families, ∀ i j, i ≠ j →
      ¬ Nonempty (system (a i) ≃o system (a j)) := by
  obtain ⟨e⟩ := many
  exact ⟨fun i => (e i).out,fun i j d s =>
    d (e.injective ((e i).out_eq.symm.trans ((Quotient.sound s).trans (e j).out_eq)))⟩

/-- The entire powerset of the lattice has this same size. -/
theorem upper : Nonempty (Set L ↪ Families) := by
  obtain ⟨f⟩ := region_codes
  exact ⟨⟨fun S => f '' S, Set.image_injective.mpr f.injective⟩⟩


end
end CantorSpace.NullPieces.BlockCodes
