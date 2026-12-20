/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RemovalCardinality
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # One exceptional region requiring continuum many tests

Inside the order interval of a single dense null with no exact
subpart, construct one fixed region that cannot be distinguished
from all its proper subregions by fewer than continuum many
disappearance tests. The lower bound applies to an individual
transcript, even if later tests depend on earlier answers.
-/

open Cardinal
open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
variable {ι : Type*}

theorem encode_union (S T : Set (Set ℕ)) : encode (S ∪ T) = encode S ⊔ encode T := by
  rw [encode,Set.image_union,sSup_union,encode,encode]
  exact sup_sup_distrib_left _ _ _

/-- The same region works regardless of the allowed tests. -/
def hard : L := encode Set.univ

def omitted (s : Set ℕ) : L := encode {s}ᶜ

theorem hard_mem : hard ∈ Regions :=
  ⟨encode_dense _,encode_null _,fun _ l => universal_no_gdelta (l.trans (encode_le _))⟩

theorem omitted_mem (s) : omitted s ∈ Regions :=
  ⟨encode_dense _,encode_null _,fun _ l => universal_no_gdelta (l.trans (encode_le _))⟩

theorem omitted_lt (s) : omitted s < hard :=
  lt_of_le_not_ge ((encode_le_iff _ _).mpr (Set.subset_univ _)) fun l =>
    (encode_le_iff _ _).mp l (Set.mem_univ s) rfl

theorem omitted_sup {s t} (n : s ≠ t) : omitted s ⊔ omitted t = hard := by
  have h : {s}ᶜ ∪ ({t}ᶜ : Set (Set ℕ)) = Set.univ := Set.eq_univ_of_forall
    fun a => or_iff_not_imp_left.mpr fun l => by
      have e : a = s := not_not.mp l
      exact fun b => n (e.symm.trans b)
  rw [omitted,omitted,← encode_union,h,hard]

/-- A test which removes the union whenever it removes both arguments
can distinguish the hard region from at most one of these neighbors. -/
theorem transcript_bound (p : ι → L → Prop)
    (join : ∀ i A B, p i (A ⊔ B) ↔ p i A ∧ p i B)
    (identify : ∀ A ∈ Regions, A < hard → (∀ i, p i A ↔ p i hard) → False) :
    Nonempty (Set ℕ ↪ {i // ¬ p i hard}) := by
  have k (s) : ∃ i : {i // ¬ p i hard}, p i.val (omitted s) := by
    by_contra! h
    apply identify _ (omitted_mem s) (omitted_lt s)
    intro i
    refine ⟨fun a => by_contra fun b => h ⟨i,b⟩ a,fun a => ?_⟩
    exact ((join _ _ _).mp (by rwa [sup_eq_right.mpr (omitted_lt s).le])).1
  choose i e using k
  refine ⟨⟨i,fun s t r => ?_⟩⟩
  by_contra n
  have a := e s
  rw [r] at a
  exact (i t).property ((congrArg (p (i t).val) (omitted_sup n)).mp
    ((join _ _ _).mpr ⟨a,e t⟩))

theorem removal_transcript {T : ι → Type*} [∀ i, SigmaFrame (T i)]
    (b : ∀ i, X →σ T i)
    (identify : ∀ A ∈ Regions, A < hard →
      (∀ i, pullback (b i) A = ⊥ ↔ pullback (b i) hard = ⊥) → False) :
    Nonempty (Set ℕ ↪ {i // pullback (b i) hard ≠ ⊥}) := by
  apply transcript_bound (fun i Z => pullback (b i) Z = ⊥) _ identify
  intro i A B
  rw [pullback_sup, sup_eq_bot_iff]

end
end CantorSpace.NullPieces.BlockCodes
