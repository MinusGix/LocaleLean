/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSymmetry
import LocaleLean.Integration.BeyondGDelta

/-! # Coding arbitrary sets of reals inside one null sublocale

Choose disjoint coordinate blocks of summable all-heads costs. A closed
region forbids a selection of the blocks. In its smallest dense part,
arbitrarily late unused blocks can still occur. Distinct codes thus have
separate open tests, even after taking arbitrary joins of codes.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration NoAlarm Toggle
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

/-- Different blocks have disjoint coordinates, all at least the block index. -/
def slot (n : ℕ) := (Finset.range (n+2)).image (Nat.pair n)

theorem late {n i} (mem : i ∈ slot n) : n ≤ i := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
  exact Nat.left_le_pair _ _

theorem unique {n k i} (a : i ∈ slot n) (b : i ∈ slot k) : n = k := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp a
  obtain ⟨r, _, eq⟩ := Finset.mem_image.mp b
  exact (Nat.pair_eq_pair.mp eq.symm).1

def heads (s : Finset ℕ) : X := randomMap (cylinder s (fun _ => true)).elt

def event (n : ℕ) : X := heads (slot n)

theorem event_cost (n : ℕ) : μ (event n) = (2⁻¹ : ℝ≥0∞) ^ (n+2) := by
  have inj : Function.Injective (Nat.pair n) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  rw [event, heads, randomValuation_map, cylinder_probability, slot,
    Finset.card_image_of_injective _ inj, Finset.card_range]

theorem total : ∑' n, μ (event n) = 2⁻¹ := by
  simp_rw [event_cost, pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_two, ← mul_assoc,
    ENNReal.mul_inv_cancel] <;> norm_num

open Classical in
def alarmFor (S : Set ℕ) : X := σSup fun n => if n ∈ S then event n else ⊥

theorem alarm_le (S : Set ℕ) (v : X) : alarmFor S ≤ v ↔ ∀ n ∈ S, event n ≤ v := by
  classical
  rw [alarmFor, σSup_le_iff]
  exact forall_congr' fun n => by by_cases h : n ∈ S <;> simp [h]

theorem alarm_proper (S : Set ℕ) : alarmFor S ≠ ⊤ := by
  have le := (alarm_le S (σSup event)).mpr (fun n _ => le_σSup _ n)
  have small := ((μ).mono le).trans (TailLaw.countable_subadditive _ μ)
  rw [total] at small
  intro eq
  rw [eq, SigmaValuation.IsProbabilityValuation.measure_top] at small
  norm_num at small

private theorem flip_outside {s : Finset ℕ} {i : ℕ} (h : i ∉ s) :
    flip {i} (heads s) = heads s := by
  change randomMap (TopologicalSpace.Opens.comap (bits {i}) (cylinder s _).elt) = randomMap _
  apply congrArg randomMap
  ext x
  change bits {i} x ∈ (cylinder s (fun _ => true)).elt ↔ x ∈ (cylinder s _).elt
  rw [mem_cylinder, mem_cylinder]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have ne : j ≠ i := by rintro rfl; exact h hj
  simp [bits_apply, ne]

private theorem flip_alarm {S : Set ℕ} {n i} (skip : n ∉ S) (mem : i ∈ slot n) :
    flip {i} (alarmFor S) = alarmFor S := by
  classical
  rw [alarmFor, (Toggle.flip _).map_σSup]
  congr 1
  funext k
  by_cases h : k ∈ S
  · rw [ite_eq_left h]
    exact flip_outside (fun hk => skip ((unique mem hk).symm ▸ h))
  rw [ite_eq_right h, (Toggle.flip _).map_bot]

private theorem delete_bit {s : Finset ℕ} {i} (hi : i ∉ s) :
    heads (insert i s) ⊔ flip {i} (heads (insert i s)) = heads s := by
  let U := (cylinder (insert i s) (fun _ => true)).elt
  change randomMap U ⊔ randomMap (TopologicalSpace.Opens.comap (bits {i}) U) = randomMap _
  rw [← randomMap.map_sup]
  apply congrArg randomMap
  ext x
  change x ∈ U ∨ bits {i} x ∈ U ↔ x ∈ (cylinder s (fun _ => true)).elt
  have same : (∀ j ∈ s, bits {i} x j = true) ↔ (∀ j ∈ s, x j = true) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have ne : j ≠ i := by rintro rfl; exact hi hj
    simp [bits_apply, ne]
  simp only [U, mem_cylinder, Finset.forall_mem_insert, same]
  cases h : x i <;> simp [bits_apply, h]

/-- Unused coordinates cannot force a comparison between invariant tests. -/
theorem cancel_heads (s : Finset ℕ) (a b : X)
    (fix : ∀ i ∈ s, flip {i} a = a ∧ flip {i} b = b)
    (h : a ⊓ heads s ≤ b) : a ≤ b := by
  induction s using Finset.induction_on with
  | empty =>
    have top : heads ∅ = ⊤ := by
      rw [heads, ← randomMap.map_top]
      exact congrArg randomMap (by ext; simp)
    rwa [top, inf_top_eq] at h
  | @insert i s hi ih =>
    obtain ⟨ha, hb⟩ := fix i (Finset.mem_insert_self _ _)
    have step := (flip {i}).monotone h
    rw [(Toggle.flip _).map_inf, ha, hb] at step
    apply ih (fun j hj => fix j (Finset.mem_insert_of_mem hj))
    rw [← delete_bit hi, inf_sup_left]
    exact sup_le h step

/-- Smallest dense part of the closed region avoiding the selected blocks. -/
def core (S : Set ℕ) : L := clearCongr (SigmaIdeal.principal (alarmFor S))

theorem core_not_le (S : Set ℕ) : ¬ core S ≤ openSub (alarmFor S) := by
  intro h
  have z : (core S).rel ⊥ (alarmFor S) := (clearCongr_rel_bot _ _).mpr (le_refl (alarmFor S))
  have eq := (core S).trans z ((core S).symm ((le_open_iff_top_rel _ _).mp h))
  exact alarm_proper S (top_unique ((clearCongr_rel_bot _ _).mp eq))

/-- Extra restrictions fixed by the unused coordinate flips do
not affect the unused-block test. -/
theorem invariant_core_le (S : Set ℕ) (u v : X)
    (f : ∀ n, ∀ i ∈ slot n, flip {i} u = u)
    (often : ∀ k, ∃ n ≥ k, n ∉ S ∧ event n ≤ v) :
    clearCongr (SigmaIdeal.principal (alarmFor S ⊔ u)) ≤ openSub v := by
  apply (clear_principal_le_iff _ _).mpr
  intro a e
  change (alarmFor S ⊔ u) ⊓ v = ((alarmFor S ⊔ u) ⊔ a) ⊓ v at e
  have le : a ⊓ v ≤ (alarmFor S ⊔ u) :=
    (inf_le_inf_right _ le_sup_right).trans (e.ge.trans inf_le_left)
  obtain ⟨C, cover, parts⟩ := random_prefix_cover a
  rw [← cover]
  apply σSup_le
  intro i
  have sub := (le_σSup (fun j => (C j).elt) i).trans cover.le
  rcases parts i with eq | ⟨k,w,eq⟩
  · rw [eq]
    exact bot_le (α := X)
  obtain ⟨n, nk, skip, ev⟩ := often k
  apply cancel_heads (slot n) _ _ _ ((inf_le_inf sub ev).trans le)
  intro j hj
  refine ⟨?_,by rw [(Toggle.flip _).map_sup,flip_alarm skip hj,f n j hj]⟩
  rw [eq]
  exact fixed_prefix {j} w fun r hr e =>
    hr.not_ge ((Set.mem_singleton_iff.mp e).symm ▸ nk.trans (late hj))

/-- Any open containing arbitrarily late unused events is dense on
the closed restriction. -/
theorem core_le (S : Set ℕ) (v : X)
    (often : ∀ k, ∃ n ≥ k, n ∉ S ∧ event n ≤ v) : core S ≤ openSub v := by
  simpa only [sup_bot_eq,core] using invariant_core_le S ⊥ v
    (fun _ _ _ => (Toggle.flip _).map_bot) often

/-- The unrestricted core is the ordinary smallest dense region. -/
theorem core_empty : core ∅ = (densestSub : L) := by
  have eq : alarmFor ∅ = ⊥ := bot_unique ((alarm_le _ _).mpr (by simp))
  unfold core
  rw [eq]
  apply SigmaSublocale.ext
  intro a b
  simp only [clearCongr_rel, SigmaIdeal.mem_principal, le_bot_iff, densestSub_rel]

open Classical in
/-- Index blocks by columns. Keep column 0 free for a common test. -/
def column (s : Set ℕ) (i : ℕ) := if i ∈ s then 2*i + 1 else 2*i + 2

def chosen (s : Set ℕ) : Set ℕ := {n | n.unpair.1 ∈ Set.range (column s)}

theorem selected (s : Set ℕ) (i k : ℕ) : Nat.pair (column s i) k ∈ chosen s := by
  simp only [chosen, Set.mem_ofPred_eq, Nat.unpair_pair]
  exact Set.mem_range_self _

theorem reserved (s : Set ℕ) (k : ℕ) : Nat.pair 0 k ∉ chosen s := by
  simp only [chosen, Set.mem_ofPred_eq, Nat.unpair_pair]
  rintro ⟨i,hi⟩
  unfold column at hi
  split at hi <;> omega

theorem distinct {s t : Set ℕ} (ne : s ≠ t) :
    ∃ i, ∀ k, Nat.pair (column t i) k ∉ chosen s := by
  classical
  obtain ⟨i, diff⟩ := not_forall.mp (mt Set.ext ne)
  refine ⟨i, fun k => ?_⟩
  simp only [chosen, Set.mem_ofPred_eq, Nat.unpair_pair]
  rintro ⟨j, e⟩
  unfold column at e
  have eq : j = i := by split at e <;> split at e <;> omega
  subst j
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at diff e

theorem core_separated {s t : Set ℕ} (ne : s ≠ t) :
    core (chosen s) ≤ openSub (alarmFor (chosen t)) := by
  obtain ⟨i, skip⟩ := distinct ne
  exact core_le _ _ fun k => ⟨Nat.pair _ k, Nat.right_le_pair _ _, skip k,
    (alarm_le _ _).mp le_rfl _ (selected t i k)⟩

/-- A test includes arbitrarily late all-heads events from the reserved column. -/
def Hits (v : X) : Prop := ∀ k, ∃ j ≥ k, event (Nat.pair 0 j) ≤ v

/-- A common upper region for all codes. -/
def universal : L := InfSet.sInf (openSub '' {v : X | Hits v})

theorem universal_le {v : X} (h : Hits v) : universal ≤ openSub v :=
  _root_.sInf_le (Set.mem_image_of_mem openSub h)

theorem universal_null : (μ).outerSub universal = 0 := by
  have sub : universal ≤ TailLaw.infinitelyOften event := by
    apply SigmaSublocale.le_iInf
    intro n
    refine universal_le fun k => ⟨k+n, Nat.le_add_right _ _, ?_⟩
    have le := (Nat.le_add_left n k).trans (Nat.right_le_pair 0 _)
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq, add_comm]
    exact le_σSup (fun i => event (i+n)) d
  exact le_zero_iff.mp (((μ).outerSub_mono sub).trans
    (TailLaw.borel_cantelli (by rw [total]; simp)).le)

theorem below_universal (S : Set ℕ) (free : ∀ n, Nat.pair 0 n ∉ S) :
    core S ≤ universal := by
  apply _root_.le_sInf
  rintro _ ⟨v,hv,rfl⟩
  apply core_le
  intro k
  obtain ⟨n,le,ev⟩ := hv k
  exact ⟨_, le.trans (Nat.right_le_pair _ _), free n, ev⟩

theorem universal_dense : IsDense universal :=
  IsDense.mono (core_empty.ge.trans (below_universal ∅ fun _ h => h)) densestSub_isDense

/-- Encode a collection of reals. Including the smallest dense region
makes every result dense, including the code of the empty collection. -/
def encode (A : Set (Set ℕ)) : L :=
  densestSub ⊔ SupSet.sSup ((core ∘ chosen) '' A)

theorem encode_le (A) : encode A ≤ universal :=
  sup_le (le_densestSub universal_dense)
    (_root_.sSup_le (by rintro _ ⟨s,_,rfl⟩; exact below_universal _ (reserved s)))

theorem encode_dense (A) : IsDense (encode A) := IsDense.mono le_sup_left densestSub_isDense

theorem encode_null (A) : (μ).outerSub (encode A) = 0 :=
  le_zero_iff.mp (((μ).outerSub_mono (encode_le A)).trans universal_null.le)

/-- One open per real reads its membership bit in the entire collection. -/
theorem read (A : Set (Set ℕ)) (s : Set ℕ) :
    encode A ≤ openSub (alarmFor (chosen s)) ↔ s ∉ A := by
  constructor
  · intro le hs
    exact core_not_le (chosen s) ((le_sup_of_le_right
      (_root_.le_sSup (Set.mem_image_of_mem (core ∘ chosen) hs))).trans le)
  intro miss
  apply sup_le
  · rw [← core_empty]
    apply core_le
    intro k
    exact ⟨Nat.pair (column s 0) k, Nat.right_le_pair _ _, fun h => h,
      (alarm_le _ _).mp le_rfl _ (selected s 0 k)⟩
  apply _root_.sSup_le
  rintro _ ⟨t,ht,rfl⟩
  exact core_separated (fun e => miss (e ▸ ht))

theorem encode_le_iff (A B : Set (Set ℕ)) : encode A ≤ encode B ↔ A ⊆ B := by
  refine ⟨fun le s hs => Classical.byContradiction fun miss =>
    (read A s).mp (le.trans ((read B s).mpr miss)) hs,
    fun h => sup_le_sup le_rfl (sSup_le_sSup (Set.image_mono h))⟩

/-- A full powerset of reals embeds below a single dense null region. -/
def embedding : Set (Set ℕ) ↪o Set.Iic universal :=
  OrderEmbedding.ofMapLEIff (fun A => ⟨encode A, encode_le A⟩) encode_le_iff

end
end CantorSpace.NullPieces.BlockCodes
