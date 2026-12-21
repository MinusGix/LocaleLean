/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Reconstruction

/-! # Countable selection without a countable basis

When all σ-ideals are principal, generation of the sublocale lattice by
elements admitting countable subcovers is equivalent to countable reduction
of meets of opens. The forward implication uses the distinction between
covers inside a clear piece and covers by arbitrary sublocales.
-/

open SigmaCompleteLattice

namespace Order
variable {L : Type*}

/-- Every presentation of u as a greatest lower bound has a countable
subpresentation. The empty meet is allowed. -/
def CountableMeetsAt [PartialOrder L] (u : L) : Prop :=
  ∀ S : Set L, IsGLB S u → ∃ T ⊆ S, T.Countable ∧ IsGLB T u

theorem HasCountableSubcover.sSup [CompleteLattice L] {T : Set L} (ct : T.Countable)
    (ht : ∀ x ∈ T, HasCountableSubcover x) : HasCountableSubcover (sSup T) := by
  classical
  intro S h
  have pick (z : T) := ht z z.property S ((le_sSup z.property).trans h)
  choose R sub count cov using pick
  have : Countable T := ct.to_subtype
  refine ⟨⋃ z, R z, Set.iUnion_subset sub, Set.countable_iUnion count, sSup_le fun Z hz => ?_⟩
  exact (cov ⟨Z, hz⟩).trans (sSup_le_sSup (Set.subset_iUnion R _))

end Order

namespace SigmaFrame.HasPrincipalIdeals
variable {X : Type*} [SigmaFrame X] (principal : SigmaFrame.HasPrincipalIdeals X)
include principal

/-- Arbitrary lower bounds form a σ-ideal, so meets exist. -/
theorem glb (S : Set X) : ∃ u, IsGLB S u := by
  let I : SigmaIdeal X := {
    carrier := lowerBounds S
    bot_mem := fun _ _ => bot_le
    down_closed := fun _ _ le h _ hx => le.trans (h hx)
    σSup_mem := fun f hf x hx => σSup_le f x fun i => hf i hx }
  obtain ⟨u, hu, h⟩ := principal I
  exact ⟨u, hu, fun x hx => h x hx⟩

/-- Countably many members of S already impose all its upper bounds. -/
theorem countable_upperBounds (S : Set X) :
    ∃ T ⊆ S, T.Countable ∧ upperBounds T ⊆ upperBounds S := by
  let I : SigmaIdeal X := {
    carrier := {x | ∃ T ⊆ S, T.Countable ∧ ∀ y ∈ upperBounds T, x ≤ y}
    bot_mem := ⟨∅, Set.empty_subset _, Set.countable_empty, fun _ _ => bot_le⟩
    down_closed := by
      rintro x y le ⟨T, sub, ct, h⟩
      exact ⟨T, sub, ct, fun z hz => le.trans (h z hz)⟩
    σSup_mem := by
      intro f hf
      change ∀ i, ∃ T ⊆ S, T.Countable ∧ ∀ y ∈ upperBounds T, f i ≤ y at hf
      choose T sub ct upper using hf
      refine ⟨⋃ i, T i, Set.iUnion_subset sub, Set.countable_iUnion ct, fun y hy =>
        σSup_le _ _ fun i => upper i y fun x hx => hy (Set.mem_iUnion.mpr ⟨i, hx⟩)⟩ }
  obtain ⟨u, ⟨T, sub, ct, h⟩, max⟩ := principal I
  refine ⟨T, sub, ct, fun y hy x hx => (max x ?_).trans (h y hy)⟩
  exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.countable_singleton _,
    fun z hz => hz (Set.mem_singleton x)⟩

/-- Relative pseudocomplements are available without a Heyting instance. -/
theorem implication (v u : X) : ∃ w, ∀ x, x ≤ w ↔ x ⊓ v ≤ u := by
  let I : SigmaIdeal X := {
    carrier := {x | x ⊓ v ≤ u}
    bot_mem := by simp
    down_closed := fun _ _ le h => (inf_le_inf_right v le).trans h
    σSup_mem := by
      intro f hf
      change σSup f ⊓ v ≤ u
      rw [inf_comm, SigmaFrame.inf_σSup_eq]
      exact σSup_le _ _ fun i => by rw [inf_comm]; exact hf i }
  obtain ⟨w, hw, h⟩ := principal I
  exact ⟨w, fun x => ⟨fun le => I.down_closed le hw, h x⟩⟩

end SigmaFrame.HasPrincipalIdeals

private theorem lift_countable_image {X Y : Type*} (f : X → Y) {S : Set X} {T : Set Y}
    (sub : T ⊆ f '' S) (ct : T.Countable) : ∃ R ⊆ S, R.Countable ∧ T ⊆ f '' R := by
  have pick (y : T) : ∃ x ∈ S, f x = y := sub y.property
  choose g hg eq using pick
  have : Countable T := ct.to_subtype
  exact ⟨Set.range g, Set.range_subset_iff.mpr hg, Set.countable_range _,
    fun y hy => ⟨g ⟨y, hy⟩, Set.mem_range_self _, eq ⟨y, hy⟩⟩⟩

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Testing against covers by closed sublocales gives the necessary condition. -/
theorem countableMeetsAt_of_clear (u : X)
    (hc : Order.HasCountableSubcover (clearCongr (SigmaIdeal.principal u))) :
    Order.CountableMeetsAt u := by
  intro S hs
  have test (T : Set X) (sub : T ⊆ S) :
      clearCongr (SigmaIdeal.principal u) ≤ sSup (closedSub '' T) ↔ IsGLB T u := by
    rw [clear_principal_le_iff]
    have rel (a : X) : (sSup (closedSub '' T)).rel u (u ⊔ a) ↔ a ∈ lowerBounds T := by
      constructor
      · intro h v hv
        have e : u ⊔ v = u ⊔ a ⊔ v := h _ (Set.mem_image_of_mem closedSub hv)
        exact le_trans (le_sup_right.trans le_sup_left)
          (e.symm.le.trans (sup_le (hs.1 (sub hv)) le_rfl))
      rintro h _ ⟨v, hv, rfl⟩
      change u ⊔ v = (u ⊔ a) ⊔ v
      rw [sup_assoc, sup_eq_right.mpr (h hv)]
    exact ⟨fun h => ⟨fun _ hv => hs.1 (sub hv), fun a ha => h a ((rel a).mpr ha)⟩,
      fun h a ha => h.2 ((rel a).mp ha)⟩
  obtain ⟨T, sub, ct, le⟩ := hc _ ((test S (fun _ h => h)).mpr hs)
  obtain ⟨R, incl, count, contains⟩ := lift_countable_image _ sub ct
  exact ⟨R, incl, count, (test R incl).mp (le.trans (sSup_le_sSup contains))⟩

/-- The cover condition on each clear piece is exactly countable
reduction of meets at the corresponding open. -/
theorem clear_countable_iff (principal : SigmaFrame.HasPrincipalIdeals X) (u : X) :
    Order.HasCountableSubcover (clearCongr (SigmaIdeal.principal u)) ↔
    Order.CountableMeetsAt u := by
  refine ⟨countableMeetsAt_of_clear u, fun red S h => ?_⟩
  choose v _hv rep using fun Y : SigmaSublocale X => greatest_rep principal Y u
  have below (Y) : u ≤ v Y := (rep Y u).mp (by rw [sup_idem]; exact Y.refl _)
  have meet : IsGLB (v '' S) u := by
    refine ⟨by rintro _ ⟨Y, _, rfl⟩; exact below Y, fun a ha =>
      (clear_principal_le_iff u _).mp h a fun Y hy => ?_⟩
    exact (rep Y a).mpr (ha (Set.mem_image_of_mem _ hy))
  obtain ⟨T, sub, ct, glb⟩ := red _ meet
  obtain ⟨R, incl, count, contains⟩ := lift_countable_image _ sub ct
  refine ⟨R, incl, count, (clear_principal_le_iff u _).mpr fun a ha => glb.2 fun x hx => ?_⟩
  obtain ⟨Y, hy, rfl⟩ := contains hx
  exact (rep Y a).mp (ha Y hy)


/-- The largest open killed by Y. -/
theorem greatest_zero (principal : SigmaFrame.HasPrincipalIdeals X) (Y : SigmaSublocale X) :
    ∃ v, ∀ a, Y.rel ⊥ a ↔ a ≤ v := by
  obtain ⟨v, _, h⟩ := greatest_rep principal Y ⊥
  exact ⟨v, by simpa only [bot_sup_eq] using h⟩

theorem le_open_iff_top_rel (Y : SigmaSublocale X) (w : X) :
    Y ≤ openSub w ↔ Y.rel ⊤ w := by
  constructor
  · intro h
    exact h _ _ (show ⊤ ⊓ w = w ⊓ w by simp)
  intro h a b hab
  have e (x : X) : Y.rel x (x ⊓ w) := by
    simpa only [inf_top_eq] using Y.inf_congr (Y.refl x) h
  change a ⊓ w = b ⊓ w at hab
  exact Y.trans (e a) (hab.symm ▸ Y.symm (e b) : Y.rel (a ⊓ w) b)

/-- A clear piece makes every open complemented. -/
theorem clear_complement {u v w : X} (hw : ∀ x, x ≤ w ↔ x ⊓ v ≤ u) :
    (clearCongr (SigmaIdeal.principal u)).rel ⊤ (v ⊔ w) := by
  intro x
  simp only [SigmaIdeal.mem_principal, top_inf_eq]
  refine ⟨fun h => inf_le_right.trans h, fun h => ?_⟩
  have le := (hw x).mpr ((inf_comm x v).le.trans ((inf_le_inf_right x le_sup_left).trans h))
  exact (le_inf (le.trans le_sup_right) le_rfl).trans h

/-- A sublocale of a clear piece is clear for its own zero class. -/
theorem eq_clear_of_le_clear {Y : SigmaSublocale X} {u v : X}
    (le : Y ≤ clearCongr (SigmaIdeal.principal u)) (zero : ∀ a, Y.rel ⊥ a ↔ a ≤ v) :
    Y = clearCongr (SigmaIdeal.principal v) := by
  have kill := (zero v).mpr le_rfl
  have join (a : X) : Y.rel a (a ⊔ v) := by
    simpa only [sup_bot_eq] using Y.sup_congr (Y.refl a) kill
  refine le_antisymm (fun a b hab => Y.trans (join a)
    (Y.trans (le _ _ ?_) (Y.symm (join b)))) ((clear_principal_le_iff v Y).mpr ?_)
  · intro x
    simp only [SigmaIdeal.mem_principal, inf_sup_right, sup_le_iff]
    have uv : u ≤ v := (zero u).mp (le _ _ ((clearCongr_rel_bot _ _).mpr le_rfl))
    have step {a b : X} (e : a ⊓ x ≤ v ↔ b ⊓ x ≤ v) (h : a ⊓ x ≤ u ∧ v ⊓ x ≤ u) :
        b ⊓ x ≤ u ∧ v ⊓ x ≤ u :=
      ⟨(le_inf (e.mp (h.1.trans uv)) inf_le_right).trans h.2, h.2⟩
    exact ⟨step (hab x), step (hab x).symm⟩
  intro a h
  exact le_sup_right.trans ((zero _).mp (Y.trans kill h))

/-- Every part of a clear piece is its restriction to an open. -/
theorem open_on_clear (principal : SigmaFrame.HasPrincipalIdeals X)
    {Y : SigmaSublocale X} {u : X} (le : Y ≤ clearCongr (SigmaIdeal.principal u)) :
    ∃ w, Y = clearCongr (SigmaIdeal.principal u) ⊓ openSub w := by
  obtain ⟨v, zero⟩ := greatest_zero principal Y
  obtain ⟨w, hw⟩ := principal.implication v u
  have kill := (zero v).mpr le_rfl
  refine ⟨w, le_antisymm (le_inf le ((le_open_iff_top_rel Y w).mpr ?_)) ?_⟩
  · have eq : Y.rel w (v ⊔ w) := by
      simpa only [bot_sup_eq] using Y.sup_congr kill (Y.refl w)
    exact Y.trans (le _ _ (clear_complement hw)) (Y.symm eq)
  rw [eq_clear_of_le_clear le zero]
  intro a b hab
  apply (openSub_inf_rel' _ _ _ _).mpr
  intro x
  have uv : u ≤ v := (zero u).mp (le _ _ ((clearCongr_rel_bot _ _).mpr le_rfl))
  have test (a : X) : (a ⊓ w) ⊓ x ≤ u ↔ a ⊓ (w ⊓ x) ≤ v := by
    rw [inf_assoc]
    exact ⟨fun h => h.trans uv, fun h =>
      (le_inf (inf_le_right.trans inf_le_left) h).trans ((hw w).mp le_rfl)⟩
  exact (test a).trans ((hab (w ⊓ x)).trans (test b).symm)

/-- Covers by subpieces of a clear piece always reduce to countable ones.
The conclusion only concerns internal covers. -/
theorem internal_clear_selection (principal : SigmaFrame.HasPrincipalIdeals X)
    {u : X} (S : Set (SigmaSublocale X))
    (sub : ∀ Y ∈ S, Y ≤ clearCongr (SigmaIdeal.principal u)) :
    ∃ R ⊆ S, R.Countable ∧ sSup S ≤ sSup R := by
  let C := clearCongr (SigmaIdeal.principal u)
  choose w hw using fun Y : S => open_on_clear principal (sub Y Y.property)
  obtain ⟨T, incl, ct, upper⟩ := principal.countable_upperBounds (Set.range w)
  let f (x : X) := C ⊓ openSub x
  refine ⟨f '' T, ?_, ct.image f, sSup_le fun Y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Z, rfl⟩ := incl hx
    exact (show f (w Z) = Z.val from (hw Z).symm) ▸ Z.property
  let Z : S := ⟨Y, hy⟩
  change Z.val ≤ _
  rw [hw Z]
  rcases T.eq_empty_or_nonempty with rfl | ne
  · have le : w Z ≤ ⊥ := upper (show (⊥ : X) ∈ upperBounds ∅ by simp) (Set.mem_range_self _)
    rw [le_bot_iff.mp le, openSub_bot, inf_bot_eq]
    exact bot_le
  obtain ⟨g, rfl⟩ := ct.exists_eq_range ne
  have ub : σSup g ∈ upperBounds (Set.range g) := by
    rintro _ ⟨i, rfl⟩
    exact le_σSup _ _
  have le := upper ub (Set.mem_range_self Z)
  refine (inf_le_inf_left C (openSub_mono le)).trans ?_
  rw [inf_openSub_σSup]
  exact iSup_le _ _ fun i => le_sSup (Set.mem_image_of_mem f (Set.mem_range_self i))

/-- Exact criterion for generation by elements with countable subcovers. -/
theorem generated_iff_countableMeets (principal : SigmaFrame.HasPrincipalIdeals X) :
    Order.GeneratedByCountableSubcovers (SigmaSublocale X) ↔
    ∀ u : X, Order.CountableMeetsAt u := by
  constructor
  · intro gen u
    apply (clear_countable_iff principal u).mp
    let C := clearCongr (SigmaIdeal.principal u)
    let S := {Y : SigmaSublocale X | Y ≤ C ∧ Order.HasCountableSubcover Y}
    obtain ⟨R, sub, ct, cov⟩ := internal_clear_selection principal S fun _ h => h.1
    have eq : C = sSup R := le_antisymm
      ((gen C _ fun k hk h => le_sSup (show k ∈ S from ⟨h, hk⟩)).trans cov)
      (sSup_le fun _ h => (sub h).1)
    change Order.HasCountableSubcover C
    rw [eq]
    exact Order.HasCountableSubcover.sSup ct fun _ h => (sub h).2
  exact fun h _ _ le => le_of_clear_le principal fun u =>
    le _ ((clear_countable_iff principal u).mpr (h u))

end SigmaSublocale
