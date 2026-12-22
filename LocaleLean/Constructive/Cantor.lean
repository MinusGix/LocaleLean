/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Compare
import LocaleLean.Constructive.Shift
import LocaleLean.Constructive.Wander
import LocaleLean.Integration.NullSymmetry
import LocaleLean.Measure.LawTransport
import LocaleLean.SigmaSublocale.OfSet

/-! # Comparison with Cantor space

The space of coins in this folder has sets of finite words as opens, and its law counts words. The
rest of the library uses the open sets of `ℕ → Bool` and the product measure. This file, which is
classical, shows that they are the same.

* `cantorIso`: the opens agree. Classically every open is also listed (`listedIso`).
* `fair_lt`: the fair law is the measure `cantorValuation`, seen from below.
* `ran_rel_iff`, `randomIso`, `listedRandomIso`: the random parts agree, as sublocales and as
  spaces.
* `sequences_flips`, `sequences_swaps`, `sequences_shifts`, `sequences_reindex`: flipping,
  exchanging, dropping and re-reading coins agree.
* `finite_flips_zero_one`, `exchange_zero_one`, `drop_zero_one`, `readBy_zero_one`,
  `slide_zero_one`: the zero-one laws on Cantor space, as consequences of the laws proved without
  choice.

The classical input for the opens is the fan theorem (`fan`), see `Fan.lean`.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaSublocale MeasureTheory TopologicalSpace

namespace Constructive
open CoinOpen LowerValuation CantorSpace

theorem start_eq_iff {x y : ℕ → Bool} {n : ℕ} :
    start x n = start y n ↔ ∀ i < n, x i = y i := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have e : start x n ++ [x n] = start y n ++ [y n] ↔ start x n = start y n ∧ x n = y n :=
      ⟨fun h => (List.append_inj' h rfl).imp_right List.singleton_inj.mp,
        fun h => by rw [h.1, h.2]⟩
    rw [start, start, e, ih]
    constructor
    · intro ⟨h, k⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      exacts [h i hi, k]
    · exact fun h => ⟨fun i hi => h i (hi.trans (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩

/-- **Classically opens are determined by their sequences.** -/
theorem hasPoints : HasPoints := by
  intro U V h w hw
  by_contra no
  have step (v : {v // ¬ V.mem v}) : ∃ b, ¬ V.mem (v.1 ++ [b]) := by
    by_contra! all
    exact v.2 (V.glue all)
  choose b hb using step
  let s (n : ℕ) : {v // ¬ V.mem v} := n.rec ⟨w, no⟩ fun _ v => ⟨v.1 ++ [b v], hb v⟩
  let y (n : ℕ) : Bool := b (s n)
  have hs (n : ℕ) : (s n).1 = w ++ start y n := by
    induction n with
    | zero => exact (List.append_nil w).symm
    | succ n ih =>
      change (s n).1 ++ [b (s n)] = w ++ (start y n ++ [y n])
      rw [ih, List.append_assoc]
  obtain ⟨n, hn⟩ := h (cat w y) ⟨w.length, by rwa [start_cat_length]⟩
  obtain ⟨u, hu⟩ := start_add (cat w y) n w.length
  apply (s n).2
  rw [hs, ← start_cat, Nat.add_comm, hu]
  exact V.append u hn

/-- The fan theorem holds classically. -/
theorem fan : Fan := hasPoints_iff_fan.mp hasPoints

/-- The sequences in an open. -/
def sequences (U : CoinOpen) : Opens (ℕ → Bool) where
  carrier := {x | Passes U x}
  is_open' := by
    refine isOpen_iff_forall_mem_open.mpr fun x ⟨n, hn⟩ =>
      ⟨PiNat.cylinder x n, fun y hy => ⟨n, ?_⟩, PiNat.isOpen_cylinder _ x n,
        PiNat.self_mem_cylinder x n⟩
    rwa [start_eq_iff.mpr hy]

theorem mem_sequences {U : CoinOpen} {x : ℕ → Bool} : x ∈ sequences U ↔ Passes U x := Iff.rfl

/-- The words whose sequences are all in the set. -/
def wordsIn (O : Opens (ℕ → Bool)) : CoinOpen where
  mem w := ∀ x, start x w.length = w → x ∈ O
  append {w} u h x hx := h x (by
    rw [List.length_append] at hx
    rw [← take_start x (Nat.le_add_right w.length u.length), hx, List.take_left])
  glue {w} h x hx := h (x w.length) x (by
    rw [List.length_append, List.length_singleton, start, hx])

theorem sequences_wordsIn (O : Opens (ℕ → Bool)) : sequences (wordsIn O) = O := by
  ext x
  constructor
  · exact fun ⟨n, h⟩ => h x (by rw [start_length])
  · intro hx
    obtain ⟨_, ⟨y, n, rfl⟩, hy, le⟩ :=
      (PiNat.isTopologicalBasis_cylinders _).exists_subset_of_mem_open hx O.isOpen
    refine ⟨n, fun z hz => le fun i hi => ?_⟩
    rw [start_length] at hz
    exact (start_eq_iff.mp hz i hi).trans (hy i hi)

theorem sequences_le {U V : CoinOpen} : sequences U ≤ sequences V ↔ U ≤ V :=
  ⟨fun h => hasPoints U V fun _ => @h _, fun h _ => Exists.imp fun _ => h _⟩

/-- **The opens of the space of coins are the opens of Cantor space.** -/
def cantorIso : CoinOpen ≃o Opens (ℕ → Bool) where
  toFun := sequences
  invFun := wordsIn
  left_inv _ := le_antisymm (sequences_le.mp (sequences_wordsIn _).le)
    (sequences_le.mp (sequences_wordsIn _).ge)
  right_inv := sequences_wordsIn
  map_rel_iff' := sequences_le

/-! ### The fair law -/

open Classical in
theorem many_iff {A : List Bool → Prop} {n : ℕ} {k : ℤ} :
    Many A n k ↔ k ≤ (words n).countP (A ·) := by
  induction n generalizing A k with
  | zero =>
    change (k ≤ 0 ∨ k ≤ 1 ∧ A []) ↔ _
    by_cases h : A [] <;> simp [words, h]
    omega
  | succ n ih =>
    change (∃ i j, k ≤ i + j ∧ Many _ n i ∧ Many _ n j) ↔ _
    simp only [ih, words, List.countP_append, List.countP_map, Function.comp_def, Nat.cast_add]
    exact ⟨fun ⟨i, j, h, hi, hj⟩ => by omega, fun h => ⟨_, _, h, le_rfl, le_rfl⟩⟩

theorem measure_word (w : List Bool) :
    cantorMeasure {x | start x w.length = w} = 2⁻¹ ^ w.length := by
  have h := cylinder_probability (Finset.range w.length) (cat w fun _ => false)
  rw [Finset.card_range] at h
  rw [← h]
  change _ = cantorMeasure _
  congr 1
  ext x
  change start x w.length = w ↔ x ∈ (CantorSpace.cylinder _ _).elt
  rw [CantorSpace.mem_cylinder]
  conv_lhs => rw [← start_cat_length w (fun _ => false), start_length, start_eq_iff]
  simp

theorem measurableSet_start (n : ℕ) (w : List Bool) : MeasurableSet {x | start x n = w} := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨PiNat.cylinder x n, fun y hy => ?_, PiNat.isOpen_cylinder _ x n, PiNat.self_mem_cylinder x n⟩)
  exact (start_eq_iff.mpr hy).trans hx

theorem nodup_words (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    refine List.nodup_append.mpr ⟨ih.map (List.cons_injective), ih.map (List.cons_injective), ?_⟩
    intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp at e

open Classical in
/-- The sequences whose first `n` terms are in `A` have measure `k / 2 ^ n`, where `k` is the number
of words of length `n` in `A`. -/
theorem measure_words (A : List Bool → Prop) (n : ℕ) :
    cantorMeasure {x | A (start x n)} = (words n).countP (A ·) * 2⁻¹ ^ n := by
  have key (L : List (List Bool)) (nd : L.Nodup) (len : ∀ w ∈ L, w.length = n) :
      cantorMeasure {x | start x n ∈ L ∧ A (start x n)} = L.countP (A ·) * 2⁻¹ ^ n := by
    induction L with
    | nil => simp
    | cons w L ih =>
      have ih := ih nd.of_cons fun v hv => len v (.tail _ hv)
      have hw := len w (.head _)
      by_cases h : A w
      · have e : {x | start x n ∈ w :: L ∧ A (start x n)} =
            {x | start x w.length = w} ∪ {x | start x n ∈ L ∧ A (start x n)} := by
          ext x
          simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union, hw]
          exact ⟨fun ⟨a, b⟩ => a.imp id (⟨·, b⟩), fun a => a.elim (fun a => ⟨.inl a, a ▸ h⟩)
            fun a => ⟨.inr a.1, a.2⟩⟩
        have d : Disjoint {x | start x w.length = w} {x | start x n ∈ L ∧ A (start x n)} := by
          refine Set.disjoint_left.mpr fun x hx hx' => (List.nodup_cons.mp nd).1 ?_
          have hx : start x w.length = w := hx
          rw [hw] at hx
          exact hx ▸ hx'.1
        rw [e, measure_union' d (measurableSet_start _ _), measure_word, ih, hw,
          List.countP_cons_of_pos (by simpa using h)]
        push_cast
        ring
      · have e : {x | start x n ∈ w :: L ∧ A (start x n)} =
            {x | start x n ∈ L ∧ A (start x n)} := by
          ext x
          simp only [List.mem_cons, Set.mem_ofPred_eq]
          exact ⟨fun ⟨a, b⟩ => ⟨a.resolve_left fun a => h (a ▸ b), b⟩, fun a => ⟨.inr a.1, a.2⟩⟩
        rw [e, ih, List.countP_cons_of_neg (by simpa using h)]
  rw [← key _ (nodup_words n) fun w => length_of_mem_words]
  congr 1
  ext x
  exact ⟨fun h => ⟨mem_words (start_length x n), h⟩, And.right⟩

/-- **The fair law is the measure of Cantor space.** -/
theorem fair_lt {U : CoinOpen} {n : ℕ} {k : ℤ} :
    (fair U).lt n k ↔ (k : ℝ) < (cantorValuation (sequences U)).toReal * 2 ^ n := by
  classical
  let S (m : ℕ) : Set (ℕ → Bool) := {x | U.mem (start x m)}
  have up : Monotone S := monotone_nat_of_le_succ fun m x h => U.append _ h
  have union : ⋃ m, S m = (sequences U : Set (ℕ → Bool)) := by
    ext x
    exact Set.mem_iUnion
  have value (m : ℕ) : (cantorMeasure (S m)).toReal * 2 ^ m = (words m).countP (U.mem ·) := by
    rw [measure_words, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_assoc, ← mul_pow]
    norm_num
  have at_stage (m : ℕ) : k * 2 ^ m < (words (n + m)).countP (U.mem ·) ↔
      (k : ℝ) < (cantorMeasure (S (n + m))).toReal * 2 ^ n := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_natCast, ← value, pow_add, ← mul_assoc]
    push_cast
    exact mul_lt_mul_iff_left₀ (by positivity)
  have le (m : ℕ) : (cantorMeasure (S m)).toReal ≤ (cantorValuation (sequences U)).toReal :=
    ENNReal.toReal_mono (measure_ne_top cantorMeasure _)
      (measure_mono (union ▸ Set.subset_iUnion S m))
  have lim := ((ENNReal.tendsto_toReal (measure_ne_top cantorMeasure (⋃ m, S m))).comp
    (tendsto_measure_iUnion_atTop up)).mul_const ((2 : ℝ) ^ n)
  constructor
  · rintro ⟨m, c, hc, l⟩
    exact ((at_stage m).mp (hc.trans_le (many_iff.mp l))).trans_le
      (mul_le_mul_of_nonneg_right (le _) (by positivity))
  · intro h
    change (k : ℝ) < (cantorMeasure (sequences U : Set (ℕ → Bool))).toReal * 2 ^ n at h
    rw [← union] at h
    obtain ⟨N, hN, h⟩ := ((lim.eventually (lt_mem_nhds h)).and
      (Filter.eventually_ge_atTop n)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨m, _, (at_stage m).mpr hN, many_iff.mpr le_rfl⟩

theorem fair_eq (U : CoinOpen) : fair U = ofSigma cantorValuation (sequences U) :=
  LowerReal.ext <| funext fun _ => funext fun _ => propext fair_lt

/-! ### The random part -/

theorem sequences_sup (U V : CoinOpen) : sequences (U ⊔ V) = sequences U ⊔ sequences V :=
  cantorIso.map_sup U V

theorem sequences_inf (U V : CoinOpen) : sequences (U ⊓ V) = sequences U ⊓ sequences V :=
  cantorIso.map_inf U V

theorem sequences_top : sequences ⊤ = ⊤ := cantorIso.map_top

/-- **The two random parts are the same sublocale.** -/
theorem ran_rel_iff {U V : CoinOpen} : (LowerValuation.ran fair fair_finite).rel U V ↔
    (Random.ran cantorValuation).rel (sequences U) (sequences V) := by
  rw [← ran_ofSigma cantorValuation opens_isFitted]
  change fair _ ≤ fair _ ↔ ofSigma _ _ ≤ ofSigma _ _
  rw [fair_eq, fair_eq, sequences_sup, sequences_inf]

/-- A quotient with canonical representatives is the ordinary quotient. -/
noncomputable def Rep.isoQuotient {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    {Z : SigmaSublocale X} {W : SigmaSublocale Y} (R : Rep Z) (e : X ≃o Y)
    (h : ∀ a b, Z.rel a b ↔ W.rel (e a) (e b)) : R.Space ≃o W.Quotient :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x : R.Space => SigmaSublocale.Quotient.mk W (e x.1)) fun x y => by
      rw [SigmaSublocale.Quotient.mk_le_mk, ← e.map_inf, ← h]
      rfl)
    fun q => by
      induction q using SigmaSublocale.Quotient.inductionOn with
      | _ b =>
        refine ⟨R.cls (e.symm b), SigmaSublocale.Quotient.mk_eq_mk.mpr ?_⟩
        have k := (h _ _).mp (Z.symm (R.rel (e.symm b)))
        rwa [e.apply_symm_apply] at k

/-- **The space of random coins is the random part of Cantor space.** -/
noncomputable def randomIso : RandomCoins ≃o RandomOpens :=
  (coinBase.repOf compatible_ran).isoQuotient cantorIso fun _ _ => ran_rel_iff

theorem randomIso_proj (U : CoinOpen) :
    randomIso ((coinBase.repOf compatible_ran).proj U) = randomMap (sequences U) :=
  SigmaSublocale.Quotient.mk_eq_mk.mpr (ran_rel_iff.mp
    ((LowerValuation.ran fair fair_finite).symm ((coinBase.repOf compatible_ran).rel U)))

theorem fair_lt_random {U : CoinOpen} {n : ℕ} {k : ℤ} : (fair U).lt n k ↔ (k : ℝ) <
    (randomValuation (randomIso ((coinBase.repOf compatible_ran).proj U))).toReal * 2 ^ n := by
  rw [randomIso_proj, randomValuation_map, fair_lt]

/-! ### Listed opens -/

/-- If everything is generated, then the generated opens are all opens. -/
def Generated.isoOfAll {X : Type*} [SigmaFrame X] {G : X → Prop} (all : ∀ x, Gen G x) :
    Generated G ≃o X where
  toFun := Subtype.val
  invFun x := ⟨x, all x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem gen_all (U : CoinOpen) : Gen (fun U => ∃ w, Constructive.cylinder w = U) U := by
  rw [eq_σSup_piece U]
  refine .σSup _ fun n => ?_
  by_cases h : U.mem (word n)
  · exact .base ⟨word n, CoinOpen.ext <| funext fun v => propext
      ⟨fun k => ⟨h, k.2⟩, fun k => ⟨trivial, k.2⟩⟩⟩
  · rw [show piece (U.mem (word n)) (word n) ⊤ = ⊥ from bot_unique fun v k => h k.1]
    exact .bot

/-- **Classically every open is listed.** -/
def listedIso : ListedCoins ≃o Opens (ℕ → Bool) :=
  (Generated.isoOfAll gen_all).trans cantorIso

theorem gen_random_all (U : RandomCoins) :
    Gen (fun U => ∃ w, (coinBase.repOf compatible_ran).proj (Constructive.cylinder w) = U) U := by
  obtain ⟨V, rfl⟩ := Rep.proj_surjective U
  refine (gen_all V).map _ fun _ h => ?_
  obtain ⟨w, rfl⟩ := h
  exact .base ⟨w, rfl⟩

/-- The listed space of random coins is the random part of Cantor space too. -/
noncomputable def listedRandomIso : ListedRandom ≃o RandomOpens :=
  (Generated.isoOfAll gen_random_all).trans randomIso

/-! ### Flips -/

/-- The coins that a word flips. -/
def flipped (s : List Bool) : Set ℕ := {i | s.getD i false = true}

theorem flip_one (s : List Bool) (n : ℕ) (b : Bool) :
    flip (s.drop n) [b] = [xor (s.getD n false) b] := by
  induction s generalizing n with
  | nil => simp [flip]
  | cons c s ih =>
    cases n with
    | zero => simp [flip, flip_nil]
    | succ n => simpa using ih n

theorem start_bits (s : List Bool) (x : ℕ → Bool) (n : ℕ) :
    start (NullPieces.Toggle.bits (flipped s) x) n = flip s (start x n) := by
  induction n with
  | zero => exact (flip_nil s).symm
  | succ n ih =>
    rw [start, start, ih, flip_append, start_length, flip_one, NullPieces.Toggle.bits_apply]
    by_cases h : s.getD n false = true
    · rw [ite_eq_left (show n ∈ flipped s from h), h, Bool.true_xor]
    · rw [ite_eq_right (show n ∉ flipped s from h), Bool.not_eq_true _ |>.mp h, Bool.false_xor]

/-- **The flips are the same maps.** -/
theorem sequences_flips (s : List Bool) (U : CoinOpen) :
    sequences (flips s U) = comapHom (NullPieces.Toggle.bits (flipped s)) (sequences U) := by
  ext x
  exact exists_congr fun n => by rw [start_bits]; rfl

theorem exists_flipped {m : Set ℕ} (fin : m.Finite) : ∃ s, flipped s = m := by
  classical
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨(List.range (N + 1)).map (· ∈ m), Set.ext fun i => ?_⟩
  change ((List.range (N + 1)).map fun i => decide (i ∈ m)).getD i false = true ↔ _
  by_cases h : i < N + 1
  · simp [List.getD_eq_getElem?_getD, h]
  · have : i ∉ m := fun hi => h (Nat.lt_succ_of_le (hN hi))
    simp [List.getD_eq_getElem?_getD, h, this]

/-! ### The zero-one law -/

/-- A zero-one law for the space of coins gives one for Cantor space, if the maps agree. -/
theorem zero_one_of_coins {ι : Type*} {a : ι → CoinOpen →σ CoinOpen}
    {b : ι → C(ℕ → Bool, ℕ → Bool)}
    (agree : ∀ i U, sequences (a i U) = comapHom (b i) (sequences U))
    (law : ∀ Z, Stable a Z → Deficient fair Z → Null fair Z)
    {Z : SigmaSublocale (Opens (ℕ → Bool))} (st : ∀ i, Z ≤ pullback (comapHom (b i)) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z := by
  let e : CoinOpen →σ Opens (ℕ → Bool) := cantorIso.toSigmaFrameHom
  let g : Opens (ℕ → Bool) →σ CoinOpen := cantorIso.symm.toSigmaFrameHom
  have eg : e.comp g = SigmaFrameHom.id := SigmaFrameHom.ext cantorIso.apply_symm_apply
  have back : pullback e (pullback g Z) = Z := by rw [← pullback_comp, eg, pullback_id]
  have st' : Stable a (pullback g Z) := fun i => by
    have c : (a i).comp g = g.comp (comapHom (b i)) := by
      refine SigmaFrameHom.ext fun O => cantorIso.injective ?_
      change sequences (a i (cantorIso.symm O)) = cantorIso (cantorIso.symm _)
      rw [agree, cantorIso.apply_symm_apply]
      exact congrArg _ (cantorIso.apply_symm_apply O)
    rw [← pullback_comp, c, pullback_comp]
    exact pullback_mono g (st i)
  by_cases full : ∀ O, Z ≤ openSub O → cantorValuation O = cantorValuation ⊤
  · exact .inr (opens_isFitted _ _ fun O h =>
      (Random.ran_le_openSub_iff _ opens_isFitted O).mpr (full O h))
  · push Not at full
    obtain ⟨O, le, less⟩ := full
    have less : LessThanFull fair (cantorIso.symm O) := by
      obtain ⟨n, k, a, b⟩ := (lessThanFull_ofSigma cantorValuation).mpr less
      refine ⟨n, k, ?_, ?_⟩ <;> rw [fair_eq]
      · rwa [show sequences (cantorIso.symm O) = O from cantorIso.apply_symm_apply O]
      · rwa [sequences_top]
    have null := law _ st'
      ⟨cantorIso.symm O, (pullback_mono g le).trans (pullback_openSub g O).le, less⟩
    refine .inl ((null_ofSigma _).mp fun n => ?_)
    obtain ⟨U, hU, small⟩ := null n
    refine ⟨sequences U, ?_, by rwa [LowerValuation.Small, fair_eq] at small⟩
    rw [← back]
    exact (pullback_mono e hU).trans (pullback_openSub e U).le

theorem finite_flipped (s : List Bool) : (flipped s).Finite := by
  refine (Set.finite_lt_nat s.length).subset fun i hi => ?_
  by_contra no
  have hi : s.getD i false = true := hi
  have len : s.length ≤ i := not_lt.mp no
  simp [List.getD_eq_getElem?_getD, len] at hi

/-- **Kolmogorov's zero-one law on Cantor space**, from the law proved without choice. -/
theorem finite_flips_zero_one {Z : SigmaSublocale (Opens (ℕ → Bool))}
    (st : ∀ m : Set ℕ, m.Finite → Z ≤ pullback (comapHom (NullPieces.Toggle.bits m)) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z :=
  zero_one_of_coins sequences_flips (fun _ => LowerValuation.tail_zero_one)
    fun s => st _ (finite_flipped s)

/-- Exchange the coins `k` and `k + 1`. -/
def exchange (k : ℕ) : C(ℕ → Bool, ℕ → Bool) :=
  ⟨fun x i => x (Equiv.swap k (k + 1) i), continuous_pi fun _ => continuous_apply _⟩

theorem start_exchange (k : ℕ) : ∀ (x : ℕ → Bool) (n : ℕ),
    start (exchange k x) (k + 2 + n) = adj k (start x (k + 2 + n)) := by
  induction k with
  | zero =>
    intro x n
    rw [show 0 + 2 + n = n + 1 + 1 by omega, start_cons, start_cons, start_cons, start_cons]
    have e : (fun i => exchange 0 x (i + 1 + 1)) = fun i => x (i + 1 + 1) := by
      funext i
      exact congrArg x (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    rw [e]
    change x (Equiv.swap 0 1 0) :: x (Equiv.swap 0 1 1) :: _ = _
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  | succ k ih =>
    intro x n
    rw [show k + 1 + 2 + n = k + 2 + n + 1 by omega, start_cons, start_cons]
    have e : (fun i => exchange (k + 1) x (i + 1)) = exchange k fun i => x (i + 1) := by
      funext i
      change x (Equiv.swap (k + 1) (k + 1 + 1) (i + 1)) = x (Equiv.swap k (k + 1) i + 1)
      congr 1
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [e, ih]
    change x (Equiv.swap (k + 1) (k + 1 + 1) 0) :: _ = x 0 :: _
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- **The exchanges are the same maps.** -/
theorem sequences_swaps (k : ℕ) (U : CoinOpen) :
    sequences (swaps k U) = comapHom (exchange k) (sequences U) := by
  have later {V : CoinOpen} {y : ℕ → Bool} (h : Passes V y) :
      ∃ n, V.mem (start y (k + 2 + n)) := by
    obtain ⟨n, h⟩ := h
    obtain ⟨u, hu⟩ := start_add y n (k + 2)
    exact ⟨n, by rw [Nat.add_comm, hu]; exact V.append u h⟩
  have key (x : ℕ → Bool) (n : ℕ) : (swaps k U).mem (start x (k + 2 + n)) ↔
      U.mem (start (exchange k x) (k + 2 + n)) := by
    rw [mem_swaps (by rw [start_length]; omega), start_exchange]
  ext x
  constructor
  · intro h
    obtain ⟨n, h⟩ := later h
    exact ⟨_, (key x n).mp h⟩
  · intro h
    obtain ⟨n, h⟩ := later h
    exact ⟨_, (key x n).mpr h⟩

/-- **The law of Hewitt and Savage on Cantor space**, from the law proved without choice. It is
enough that the region is stable under exchanging neighbouring coins. -/
theorem exchange_zero_one {Z : SigmaSublocale (Opens (ℕ → Bool))}
    (st : ∀ k, Z ≤ pullback (comapHom (exchange k)) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z :=
  zero_one_of_coins sequences_swaps (fun _ => LowerValuation.exchangeable_zero_one) st

/-- Drop the first `k` coins. -/
def dropCoins (k : ℕ) : C(ℕ → Bool, ℕ → Bool) :=
  ⟨fun x i => x (k + i), continuous_pi fun _ => continuous_apply _⟩

theorem drop_start (k : ℕ) (x : ℕ → Bool) (n : ℕ) :
    (start x (k + n)).drop k = start (dropCoins k x) n := by
  induction n with
  | zero => exact List.drop_eq_nil_of_le (by rw [Nat.add_zero, start_length])
  | succ n ih =>
    rw [← Nat.add_assoc, start, List.drop_append_of_le_length (by rw [start_length]; omega), ih]
    rfl

/-- **The shifts are the same maps.** -/
theorem sequences_shifts (k : ℕ) (U : CoinOpen) :
    sequences (shifts k U) = comapHom (dropCoins k) (sequences U) := by
  ext x
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨u, hu⟩ := start_add x n k
    refine ⟨n, ?_⟩
    rw [← drop_start, ← mem_shifts, Nat.add_comm, hu]
    exact (shifts k U).append u h
  · rintro ⟨n, h⟩
    exact ⟨k + n, by rw [mem_shifts, drop_start]; exact h⟩

/-- **The shift of Cantor space is ergodic for arbitrary regions**, from the law proved without
choice. -/
theorem drop_zero_one {k : ℕ} (hk : 0 < k) {Z : SigmaSublocale (Opens (ℕ → Bool))}
    (st : Z ≤ pullback (comapHom (dropCoins k)) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z :=
  zero_one_of_coins (a := fun _ : Unit => shifts k) (fun _ => sequences_shifts k)
    (fun _ st => LowerValuation.shift_zero_one hk (st ())) fun _ => st

/-- Read the coins at the places given by a rule. -/
def readBy (σ : ℕ → ℕ) : C(ℕ → Bool, ℕ → Bool) :=
  ⟨fun x i => x (σ i), continuous_pi fun _ => continuous_apply _⟩

theorem start_getD (x : ℕ → Bool) {i : ℕ} : ∀ {n : ℕ}, i < n → (start x n).getD i false = x i := by
  intro n
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    intro h
    rw [start]
    rcases Nat.lt_or_ge i n with lt | ge
    · rw [getD_append_left (by rwa [start_length]), ih lt]
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      have k := getD_append_right (start x i) [x i] 0
      rwa [start_length] at k

theorem pick_start {σ : ℕ → ℕ} {m T : ℕ} (fit : Fits σ m T) (x : ℕ → Bool) :
    pick σ m (start x T) = start (readBy σ x) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pick_add, ih (fit.mono (Nat.le_succ m) (Nat.le_refl _)), start]
    exact congrArg (fun b => _ ++ [b]) (start_getD x (fit m (Nat.lt_succ_self m)))

/-- **The rules are the same maps.** -/
theorem sequences_reindex (σ : ℕ → ℕ) (U : CoinOpen) :
    sequences (reindex σ U) = comapHom (readBy σ) (sequences U) := by
  ext x
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, h⟩ := mem_reindex.mp h
    obtain ⟨T, hT⟩ := exists_fits σ m
    obtain ⟨u, hu⟩ := start_add x n T
    have fit : Fits σ m (n + T) := hT.mono (Nat.le_refl _) (Nat.le_add_left _ _)
    refine ⟨m, ?_⟩
    rw [← pick_start fit, hu]
    exact h u (by rwa [← hu, start_length])
  · rintro ⟨m, h⟩
    obtain ⟨T, hT⟩ := exists_fits σ m
    refine ⟨T, mem_reindex_of_pick (m := m) (by rwa [start_length]) ?_⟩
    rw [pick_start hT]
    exact h

/-- **The zero-one law for rules that move coins far away, on Cantor space.** -/
theorem readBy_zero_one {far : ℕ → ℕ → ℕ} (inj : ∀ N i j, far N i = far N j → i = j)
    (wander : ∀ N i, i < N → N ≤ far N i) {Z : SigmaSublocale (Opens (ℕ → Bool))}
    (st : ∀ N, Z ≤ pullback (comapHom (readBy (far N))) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z :=
  zero_one_of_coins (fun N => sequences_reindex (far N))
    (fun _ => LowerValuation.wandering_zero_one inj wander) st

/-- **The two-sided shift is ergodic for arbitrary regions.** The coins are indexed by the integers,
and the coin at `n` is written at the place `place n`. -/
theorem slide_zero_one {z : ℤ} (nz : z ≠ 0) {Z : SigmaSublocale (Opens (ℕ → Bool))}
    (st : Z ≤ pullback (comapHom (readBy (slide z))) Z) :
    cantorValuation.outerSub Z = 0 ∨ Random.ran cantorValuation ≤ Z :=
  zero_one_of_coins (a := fun _ : Unit => reindex (slide z)) (fun _ => sequences_reindex _)
    (fun _ st => LowerValuation.two_sided_zero_one nz (st ())) fun _ => st

end Constructive
