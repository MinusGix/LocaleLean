/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Exchangeable

/-! # Reading coins at given places

`pick σ n v` is the word of the letters of `v` at the places `σ 0, …, σ (n - 1)`. If these places
are different then all words are read equally often (`total_pick`). Words read at disjoint sets of
places are independent, and this gives the variance of a sum over such words (`total_picks_sq`).
-/

namespace Constructive

/-- The letters at the places `σ 0, …, σ (n - 1)`. -/
def pick (σ : ℕ → ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, v => v.getD (σ 0) false :: pick (fun i => σ (i + 1)) n v

/-- The first `n` places are inside words of length `T`. -/
def Fits (σ : ℕ → ℕ) (n T : ℕ) : Prop := ∀ i, i < n → σ i < T

/-- The first `n` places are different. -/
def Distinct (σ : ℕ → ℕ) (n : ℕ) : Prop := ∀ i j, i < n → j < n → σ i = σ j → i = j

theorem Fits.mono {σ : ℕ → ℕ} {n n' T T' : ℕ} (h : Fits σ n T) (hn : n' ≤ n) (hT : T ≤ T') :
    Fits σ n' T' := fun i hi => Nat.lt_of_lt_of_le (h i (Nat.lt_of_lt_of_le hi hn)) hT

theorem exists_fits (σ : ℕ → ℕ) (n : ℕ) : ∃ T, Fits σ n T := by
  induction n with
  | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨T, h⟩ := ih
    refine ⟨T + σ n + 1, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with lt | ge
    · have := h i lt
      omega
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      omega

/-- One length is enough for finitely many readings. -/
theorem exists_fits_all (σ : ℕ → ℕ → ℕ) (M n : ℕ) : ∃ T, ∀ m, m ≤ M → Fits (σ m) n T := by
  induction M with
  | zero =>
    obtain ⟨T, h⟩ := exists_fits (σ 0) n
    exact ⟨T, fun m hm => by rw [Nat.le_zero.mp hm]; exact h⟩
  | succ M ih =>
    obtain ⟨T, h⟩ := ih
    obtain ⟨T', h'⟩ := exists_fits (σ (M + 1)) n
    refine ⟨T + T', fun m hm => ?_⟩
    rcases Nat.lt_or_ge M m with lt | ge
    · obtain rfl := Nat.le_antisymm hm lt
      exact h'.mono (Nat.le_refl _) (Nat.le_add_left _ _)
    · exact (h m ge).mono (Nat.le_refl _) (Nat.le_add_right _ _)

theorem length_pick (n : ℕ) : ∀ (σ : ℕ → ℕ) (v : List Bool), (pick σ n v).length = n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun σ v => congrArg Nat.succ (ih _ v)

theorem pick_congr {n : ℕ} : ∀ {σ ρ : ℕ → ℕ} {v w : List Bool},
    (∀ i, i < n → v.getD (σ i) false = w.getD (ρ i) false) → pick σ n v = pick ρ n w := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro σ ρ v w h
    rw [pick, pick, h 0 (Nat.succ_pos n), ih fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]

theorem getD_append_left : ∀ {v : List Bool} {i : ℕ}, i < v.length → ∀ u,
    (v ++ u).getD i false = v.getD i false
  | _ :: _, 0, _, _ => rfl
  | _ :: v, _ + 1, h, u => getD_append_left (v := v) (Nat.lt_of_succ_lt_succ h) u

theorem getD_append_right : ∀ (v u : List Bool) (i : ℕ),
    (v ++ u).getD (v.length + i) false = u.getD i false
  | [], u, i => by rw [List.length_nil, Nat.zero_add]; rfl
  | _ :: v, u, i => by
    rw [List.length_cons, Nat.add_right_comm]
    exact getD_append_right v u i

theorem pick_append {σ : ℕ → ℕ} {n : ℕ} {v : List Bool} (h : Fits σ n v.length) (u : List Bool) :
    pick σ n (v ++ u) = pick σ n v := pick_congr fun i hi => getD_append_left (h i hi) u

theorem getD_pick {n : ℕ} : ∀ {σ : ℕ → ℕ} {v : List Bool} {i : ℕ}, i < n →
    (pick σ n v).getD i false = v.getD (σ i) false := by
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro σ v i h
    cases i with
    | zero => rfl
    | succ i => exact ih (σ := fun i => σ (i + 1)) (Nat.lt_of_succ_lt_succ h)

theorem pick_pick {σ ρ : ℕ → ℕ} {n m : ℕ} (h : Fits ρ m n) (v : List Bool) :
    pick ρ m (pick σ n v) = pick (fun i => σ (ρ i)) m v :=
  pick_congr fun i hi => getD_pick (h i hi)

theorem pick_add (n m : ℕ) : ∀ (σ : ℕ → ℕ) (v : List Bool),
    pick σ (n + m) v = pick σ n v ++ pick (fun i => σ (n + i)) m v := by
  induction n with
  | zero => exact fun σ v => by simp only [Nat.zero_add]; rfl
  | succ n ih =>
    intro σ v
    rw [Nat.add_right_comm, pick, ih]
    refine congrArg (_ :: ·) (congrArg (_ ++ ·) (pick_congr fun i _ => ?_))
    rw [Nat.add_right_comm]

theorem pick_id : ∀ v : List Bool, pick (fun i => i) v.length v = v
  | [] => rfl
  | b :: v => by
    have h : pick (fun i => i + 1) v.length (b :: v) = pick (fun i => i) v.length v :=
      pick_congr fun _ _ => rfl
    exact congrArg (b :: ·) (h.trans (pick_id v))

theorem take_eq_pick {n : ℕ} {v : List Bool} (h : n ≤ v.length) :
    v.take n = pick (fun i => i) n v := by
  have l : (v.take n).length = n := List.length_take_of_le h
  conv_lhs => rw [← pick_id (v.take n), l]
  conv_rhs => rw [← List.take_append_drop n v]
  exact (pick_append (fun i hi => by rw [l]; exact hi) _).symm

/-! ### All words are read equally often -/

/-- Insert a letter at place `p`. -/
def put (b : Bool) : ℕ → List Bool → List Bool
  | 0, v => b :: v
  | _ + 1, [] => [b]
  | p + 1, c :: v => c :: put b p v

theorem total_put (p : ℕ) : ∀ (n : ℕ), p ≤ n → ∀ f, total (n + 1) f =
    total n (fun v => f (put false p v)) + total n (fun v => f (put true p v)) := by
  induction p with
  | zero => exact fun _ _ _ => rfl
  | succ p ih =>
    intro n h f
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [total, ih n (by omega), ih n (by omega)]
    simp only [total, put]
    omega

/-- Where the place `q` comes from when a letter has been inserted at `p`. -/
def unput (p q : ℕ) : ℕ := if q < p then q else q - 1

theorem unput_cases {p q : ℕ} (h : q ≠ p) :
    q < p ∧ unput p q = q ∨ p < q ∧ unput p q = q - 1 := by
  rcases Nat.lt_or_ge q p with lt | ge
  · exact .inl ⟨lt, ite_eq_left lt⟩
  · exact .inr ⟨Nat.lt_of_le_of_ne ge (Ne.symm h), ite_eq_right (Nat.not_lt.mpr ge)⟩

theorem getD_put_self (b : Bool) (p : ℕ) : ∀ v : List Bool, p ≤ v.length →
    (put b p v).getD p false = b := by
  induction p with
  | zero => exact fun _ _ => rfl
  | succ p ih =>
    intro v h
    match v, h with
    | c :: v, h => exact ih v (Nat.le_of_succ_le_succ h)

theorem getD_put (b : Bool) (p : ℕ) : ∀ (v : List Bool) (q : ℕ), p ≤ v.length → q ≠ p →
    (put b p v).getD q false = v.getD (unput p q) false := by
  induction p with
  | zero =>
    intro v q _ hq
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rfl
  | succ p ih =>
    intro v q h hq
    match v, h with
    | c :: v, h =>
      cases q with
      | zero => rw [unput, ite_eq_left (Nat.succ_pos p)]; rfl
      | succ q =>
        refine (ih v q (Nat.le_of_succ_le_succ h) fun e => hq (congrArg _ e)).trans ?_
        unfold unput
        rcases Nat.lt_or_ge q p with lt | ge
        · rw [ite_eq_left lt, ite_eq_left (Nat.succ_lt_succ lt)]; rfl
        · have ne : q ≠ p := fun e => hq (congrArg _ e)
          obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          rw [ite_eq_right (Nat.not_lt.mpr ge),
            ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_succ ge))]
          rfl

/-- **If the places are different, all words are read equally often.** -/
theorem total_pick (n : ℕ) : ∀ (T : ℕ) (σ : ℕ → ℕ), Fits σ n T → Distinct σ n → ∀ f,
    total T (fun v => f (pick σ n v)) * 2 ^ n = total n f * 2 ^ T := by
  induction n with
  | zero =>
    intro T σ _ _ f
    rw [Int.pow_zero, Int.mul_one]
    exact total_const T (f [])
  | succ n ih =>
    intro T σ fit dis f
    have h0 := fit 0 (Nat.succ_pos n)
    obtain ⟨T, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
    let ρ (i : ℕ) : ℕ := unput (σ 0) (σ (i + 1))
    have ne (i : ℕ) (hi : i < n) : σ (i + 1) ≠ σ 0 := fun e =>
      Nat.succ_ne_zero i (dis _ _ (Nat.succ_lt_succ hi) (Nat.succ_pos n) e)
    have fit' : Fits ρ n T := fun i hi => by
      have h1 := fit (i + 1) (Nat.succ_lt_succ hi)
      rcases unput_cases (ne i hi) with ⟨_, h⟩ | ⟨_, h⟩ <;> change unput _ _ < T <;> rw [h] <;>
        omega
    have dis' : Distinct ρ n := fun i j hi hj e => by
      refine Nat.succ.inj (dis (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) ?_)
      change unput _ _ = unput _ _ at e
      rcases unput_cases (ne i hi) with ⟨_, h⟩ | ⟨_, h⟩ <;>
        rcases unput_cases (ne j hj) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h, h'] at e <;> omega
    have read (b : Bool) (v : List Bool) (hv : v.length = T) :
        pick σ (n + 1) (put b (σ 0) v) = b :: pick ρ n v := by
      rw [pick, getD_put_self b _ v (by omega)]
      exact congrArg (b :: ·) (pick_congr fun i hi => getD_put b _ v _ (by omega) (ne i hi))
    rw [total_put (σ 0) T (by omega), total_congr fun v hv => congrArg f (read false v hv),
      total_congr fun v hv => congrArg f (read true v hv)]
    have h1 := ih T ρ fit' dis' fun v => f (false :: v)
    have h2 := ih T ρ fit' dis' fun v => f (true :: v)
    calc _ = (total T (fun v => f (false :: pick ρ n v)) * 2 ^ n +
          total T (fun v => f (true :: pick ρ n v)) * 2 ^ n) * 2 := by ring
      _ = _ := by rw [h1, h2, total]; ring

/-- Two readings at different places have the same sums. -/
theorem total_pick_eq {n T : ℕ} {σ ρ : ℕ → ℕ} (fσ : Fits σ n T) (dσ : Distinct σ n)
    (fρ : Fits ρ n T) (dρ : Distinct ρ n) (f : List Bool → ℤ) :
    total T (fun v => f (pick σ n v)) = total T fun v => f (pick ρ n v) := by
  have h := (total_pick n T σ fσ dσ f).trans (total_pick n T ρ fρ dρ f).symm
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (two_pow_pos n)) h

/-! ### Words read at disjoint sets of places -/

/-- Read first at the places `σ` and then at the places `ρ`. -/
def join (n : ℕ) (σ ρ : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then σ i else ρ (i - n)

theorem pick_join (n m : ℕ) (σ ρ : ℕ → ℕ) (v : List Bool) :
    pick (join n σ ρ) (n + m) v = pick σ n v ++ pick ρ m v := by
  rw [pick_add]
  congr 1
  · exact pick_congr fun i hi => by rw [join, ite_eq_left hi]
  · refine pick_congr fun i _ => ?_
    rw [join, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

/-- Functions of disjoint sets of coins are independent. Here one of them has mean zero. -/
theorem total_mul_pick {n T : ℕ} {σ ρ : ℕ → ℕ} (fσ : Fits σ n T) (dσ : Distinct σ n)
    (fρ : Fits ρ n T) (dρ : Distinct ρ n) (disj : ∀ i j, i < n → j < n → σ i ≠ ρ j)
    {y : List Bool → ℤ} (mean : total n y = 0) :
    total T (fun v => y (pick σ n v) * y (pick ρ n v)) = 0 := by
  have fit : Fits (join n σ ρ) (n + n) T := fun i hi => by
    unfold join
    split
    · exact fσ i ‹_›
    · exact fρ _ (by omega)
  have dis : Distinct (join n σ ρ) (n + n) := fun i j hi hj e => by
    unfold join at e
    split at e <;> split at e
    · exact dσ i j ‹_› ‹_› e
    · exact absurd e (disj _ _ ‹_› (by omega))
    · exact absurd e.symm (disj _ _ ‹_› (by omega))
    · have := dρ _ _ (by omega) (by omega) e
      omega
  have h := total_pick (n + n) T _ fit dis fun w => y (w.take n) * y (w.drop n)
  have z : total (n + n) (fun w => y (w.take n) * y (w.drop n)) = 0 := by
    rw [total_append, total_congr (g := fun _ => 0), total_const, Int.zero_mul]
    intro w hw
    rw [total_congr (g := fun v => y w * y v) fun v _ => by
      rw [(take_drop_append hw).1, (take_drop_append hw).2], total_mul, mean, Int.mul_zero]
  rw [z, Int.zero_mul] at h
  rw [total_congr (g := fun v => y ((pick (join n σ ρ) (n + n) v).take n) *
    y ((pick (join n σ ρ) (n + n) v).drop n)) fun v _ => by
      rw [pick_join, (take_drop_append (length_pick n σ v)).1,
        (take_drop_append (length_pick n σ v)).2]]
  rcases Int.mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h (Int.ne_of_gt (two_pow_pos _))

/-- The sum of `y` over the first `K` readings. -/
def picks (g : ℕ → ℕ → ℕ) (n : ℕ) (y : List Bool → ℤ) : ℕ → List Bool → ℤ
  | 0, _ => 0
  | K + 1, v => picks g n y K v + y (pick (g K) n v)

/-- **The variance of the sum over readings at disjoint sets of places.** -/
theorem total_picks_sq {g : ℕ → ℕ → ℕ} {n T K : ℕ} (fit : ∀ i, i < K → Fits (g i) n T)
    (dis : ∀ i, i < K → Distinct (g i) n)
    (disj : ∀ i j, i < j → j < K → ∀ a b, a < n → b < n → g i a ≠ g j b)
    {y : List Bool → ℤ} {B : ℤ} (mean : total n y = 0)
    (sq : ∀ w : List Bool, w.length = n → y w * y w ≤ B) :
    total T (fun v => picks g n y K v * picks g n y K v) ≤ K * B * 2 ^ T := by
  induction K with
  | zero =>
    refine Int.le_of_eq ((total_const _ 0).trans ?_)
    rw [Int.natCast_zero]
    ring
  | succ K ih =>
    have cross (J : ℕ) (hJ : J ≤ K) :
        total T (fun v => picks g n y J v * y (pick (g K) n v)) = 0 := by
      induction J with
      | zero =>
        exact (total_congr fun _ _ => Int.zero_mul _).trans
          ((total_const _ 0).trans (Int.zero_mul _))
      | succ J ih =>
        rw [total_congr (g := fun v => picks g n y J v * y (pick (g K) n v) +
          y (pick (g J) n v) * y (pick (g K) n v)) fun v _ => by rw [picks, Int.add_mul],
          total_add, ih (by omega), total_mul_pick (fit J (by omega)) (dis J (by omega))
            (fit K (by omega)) (dis K (by omega)) (fun a b => disj J K (by omega) (by omega) a b)
            mean]
        rfl
    have last : total T (fun v => y (pick (g K) n v) * y (pick (g K) n v)) ≤ B * 2 ^ T := by
      rw [← total_const]
      exact total_mono fun v _ => sq _ (length_pick n _ v)
    have h := ih (fun i hi => fit i (by omega)) (fun i hi => dis i (by omega))
      fun i j hi hj => disj i j hi (by omega)
    rw [total_congr (g := fun v => picks g n y K v * picks g n y K v +
        (2 * (picks g n y K v * y (pick (g K) n v)) + y (pick (g K) n v) * y (pick (g K) n v)))
        fun v _ => by rw [picks]; ring, total_add, total_add, total_mul, cross K (Nat.le_refl K)]
    refine Int.le_trans (Int.add_le_add h (Int.add_le_add_left last _)) (Int.le_of_eq ?_)
    rw [Int.natCast_add]
    push_cast
    ring

end Constructive
