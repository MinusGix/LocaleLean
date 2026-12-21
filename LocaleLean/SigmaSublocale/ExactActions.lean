/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.PieceActions

/-! # Specifying coframe maps on a small order of tests

Use tests closed under finite joins and nonempty countable meets.
A comparison from a meet to one test needs only countably many
constraints. Tests determine every element bounded by a test via its
upper bounds. If they cover and are countably directed, then the
coframe action can be specified on the tests alone.
-/

namespace Order

/-- The four conditions only use the partial orders. The last condition
says that the cuts of a by the range jointly determine a. -/
structure TestAction {Q R : Type*} [PartialOrder Q] [PartialOrder R] (f : Q → R) : Prop where
  bot : ∀ p, IsBot p → IsBot (f p)
  sup : ∀ p q r, IsLUB {p,q} r → IsLUB {f p,f q} (f r)
  meet : ∀ (s : ℕ → Q) r, IsGLB (Set.range s) r → IsGLB (Set.range (f ∘ s)) (f r)
  cover : ∀ a b : R, (∀ p c, c ≤ a → c ≤ f p → c ≤ b) → a ≤ b

/-- Hypotheses on an embedding of a family of tests. The witnesses
and the countable directedness have opposite variance. -/
structure TestFamily {Q L : Type*} [PartialOrder Q] [CompleteLattice L] (j : Q ↪o L) : Prop where
  bot : ∃ p, j p = ⊥
  sup : ∀ p q, ∃ r, j r = j p ⊔ j q
  inf : ∀ p q, ∃ r, j r = j p ⊓ j q
  meet : ∀ s : ℕ → Q, ∃ r, j r = ⨅ i, j (s i)
  witness : ∀ q, HasCountableSubcover (OrderDual.toDual (j q))
  determine : ∀ p x z, x ≤ j p → (∀ q, x ≤ j q → z ≤ j q) → z ≤ x
  bound : ∀ S : Set Q, S.Countable → ∃ q, ∀ r ∈ S, r ≤ q
  cover : (⨆ p, j p) = ⊤

variable {Q R L K : Type*} [PartialOrder Q] [PartialOrder R] [Coframe L] [Coframe K]
    {j : Q ↪o L} {k : R ↪o K} {f : Q → R}

/-- For countably directed joins, elements admitting countable
subcovers already lie below one member. -/
theorem HasCountableSubcover.pick {z : K} (hz : HasCountableSubcover z)
    (J : TestFamily j) {g : Q → K} (mg : Monotone g) (le : z ≤ ⨆ p, g p) :
    ∃ p, z ≤ g p := by
  rw [← sSup_range] at le
  obtain ⟨T,sub,ct,cov⟩ := hz _ le
  have lift (y : T) : ∃ p, g p = y.val := sub y.property
  choose t ht using lift
  have : Countable T := ct.to_subtype
  obtain ⟨p,hp⟩ := J.bound (Set.range t) (Set.countable_range _)
  refine ⟨p,cov.trans (sSup_le fun y hy => ?_)⟩
  exact (ht ⟨y,hy⟩).ge.trans (mg (hp _ (Set.mem_range_self _)))

namespace TestFamily
variable (J : TestFamily j)
include J

theorem bot_iff (p : Q) : IsBot p ↔ j p = ⊥ := by
  obtain ⟨q,hq⟩ := J.bot
  exact ⟨fun h => bot_unique ((j.monotone (h q)).trans hq.le),
    fun h _ => j.le_iff_le.mp (h.le.trans bot_le)⟩

theorem sup_iff (p q r : Q) : IsLUB {p,q} r ↔ j r = j p ⊔ j q := by
  have aux (a : Q) (ea : j a = j p ⊔ j q) : IsLUB {p,q} a := by
    refine ⟨?_,fun b ub => j.le_iff_le.mp ?_⟩
    · rintro _ (rfl|h)
      · exact j.le_iff_le.mp (le_sup_left.trans ea.ge)
      rw [Set.mem_singleton_iff.mp h]
      exact j.le_iff_le.mp (le_sup_right.trans ea.ge)
    rw [ea]
    exact sup_le (j.monotone (ub (Set.mem_insert _ _)))
      (j.monotone (ub (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a,e⟩ := J.sup p q
  exact ⟨fun h => (congrArg j (h.unique (aux _ e))).trans e,aux _⟩

theorem meet_iff (s : ℕ → Q) (r : Q) :
    IsGLB (Set.range s) r ↔ j r = ⨅ i, j (s i) := by
  have aux (a : Q) (ea : j a = ⨅ i, j (s i)) : IsGLB (Set.range s) a := by
    refine ⟨?_,fun b lb => j.le_iff_le.mp ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact j.le_iff_le.mp (ea.le.trans (iInf_le _ i))
    exact (le_iInf fun i => j.monotone (lb (Set.mem_range_self i))).trans ea.ge
  obtain ⟨a,e⟩ := J.meet s
  exact ⟨fun h => (congrArg j (h.unique (aux _ e))).trans e,aux _⟩

/-- A countable list from T already has meet below q. Pad the list
with a chosen element of T when the witness is empty. -/
theorem select (T : Set Q) (ne : T.Nonempty) (q : Q) (le : sInf (j '' T) ≤ j q) :
    ∃ s : ℕ → Q, (∀ i, s i ∈ T) ∧ (⨅ i, j (s i)) ≤ j q := by
  obtain ⟨U,sub,ct,cov⟩ := J.witness q (show Set Lᵒᵈ from j '' T) le
  let V : Set L := U
  obtain ⟨a,ha⟩ := ne
  have incl : j ⁻¹' V ⊆ T := fun x hx => by
    obtain ⟨y,hy,e⟩ := sub hx
    exact j.injective e ▸ hy
  obtain ⟨s,eq⟩ := (((show V.Countable from ct).preimage j.injective).insert a).exists_eq_range
    (Set.insert_nonempty _ _)
  refine ⟨s,fun i => Set.insert_subset ha incl (eq.symm ▸ Set.mem_range_self i),
    le_trans (le_sInf ?_) (show sInf V ≤ j q from cov)⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := sub hy
  obtain ⟨i,rfl⟩ := (show x ∈ Set.range s by rw [← eq]; exact Set.mem_insert_of_mem _ hy)
  exact iInf_le _ i

end TestFamily

namespace TestAction
variable (J : TestFamily j) (H : TestFamily k) (t : TestAction f)
include t

theorem mono : Monotone f := by
  intro p q le
  have lub : IsLUB {p,q} q := by
    refine ⟨?_,fun _ h => h (Set.mem_insert_of_mem _ rfl)⟩
    intro x hx
    exact hx.elim (fun e => e.le.trans le) (fun e => (Set.mem_singleton_iff.mp e).le)
  exact (t.sup p q q lub).1 (Set.mem_insert _ _)

include H in
/-- The purely relative cover test suffices for a genuine cover. -/
theorem covers : (⨆ q, k (f q)) = ⊤ := by
  apply top_unique
  conv_lhs => rw [← H.cover]
  apply iSup_le
  intro a
  refine le_trans (b := k a ⊓ ⨆ q, k (f q)) ?_ inf_le_right
  apply H.determine a _ _ inf_le_left
  intro b sub
  apply k.le_iff_le.mpr
  apply t.cover
  intro p c h l
  exact k.le_iff_le.mp ((le_inf (k.monotone h)
    ((k.monotone l).trans (le_iSup (fun q => k (f q)) p))).trans sub)


/-- Take the meet over upper tests. We use this only for elements
bounded by a test. -/
noncomputable def lowerExtension (j : Q ↪o L) (k : R ↪o K) (f : Q → R) (x : L) :=
  ⨅ p, ⨅ _ : x ≤ j p, k (f p)

omit t in
theorem lower_mono (j : Q ↪o L) (k : R ↪o K) (f : Q → R) :
    Monotone (lowerExtension j k f) :=
  fun _ _ le => le_iInf fun p => le_iInf fun h =>
    iInf_le_of_le p (iInf_le_of_le (le.trans h) le_rfl)

omit t in
theorem lower_le {x : L} {p : Q} (le : x ≤ j p) :
    lowerExtension j k f x ≤ k (f p) :=
  iInf_le_of_le p (iInf_le_of_le le le_rfl)

theorem lower_apply (j : Q ↪o L) (k : R ↪o K) (p : Q) :
    lowerExtension j k f (j p) = k (f p) :=
  le_antisymm (lower_le le_rfl)
    (le_iInf fun _ => le_iInf fun h => k.monotone (t.mono (j.le_iff_le.mp h)))

include J H

theorem lower_bot : lowerExtension j k f ⊥ = ⊥ := by
  obtain ⟨p,hp⟩ := J.bot
  exact bot_unique ((lower_le bot_le).trans
    ((H.bot_iff _).mp (t.bot p ((J.bot_iff _).mpr hp))).le)

theorem lower_sup (x y : L) :
    lowerExtension j k f (x ⊔ y) = lowerExtension j k f x ⊔ lowerExtension j k f y := by
  have m := lower_mono j k f
  refine le_antisymm ?_ (sup_le (m le_sup_left) (m le_sup_right))
  conv_rhs => unfold lowerExtension
  rw [iInf_sup_eq]
  refine le_iInf fun p => ?_
  rw [iInf_sup_eq]
  refine le_iInf fun hp => ?_
  rw [sup_iInf_eq]
  refine le_iInf fun q => ?_
  rw [sup_iInf_eq]
  refine le_iInf fun hq => ?_
  obtain ⟨r,eq⟩ := J.sup p q
  rw [← (H.sup_iff _ _ _).mp (t.sup p q r ((J.sup_iff _ _ _).mpr eq))]
  exact lower_le ((sup_le_sup hp hq).trans eq.ge)

theorem lower_meet (S : Set L) (ne : S.Nonempty) (bd : ∀ x ∈ S, ∃ p, x ≤ j p) :
    lowerExtension j k f (sInf S) = sInf (lowerExtension j k f '' S) := by
  refine le_antisymm (le_sInf ?_) (le_iInf fun q => le_iInf fun sub => ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact lower_mono j k f (sInf_le hx)
  let T := {p | ∃ x ∈ S, x ≤ j p}
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp⟩ := bd x hx
  have le : sInf (j '' T) ≤ j q := by
    refine le_trans (le_sInf ?_) sub
    intro y hy
    obtain ⟨a,ha⟩ := bd y hy
    exact J.determine a _ _ ha fun b hb => sInf_le (Set.mem_image_of_mem j
      (show b ∈ T from ⟨y,hy,hb⟩))
  obtain ⟨s,mem,cov⟩ := J.select T ⟨p,x,hx,hp⟩ q le
  obtain ⟨r,eq⟩ := J.meet s
  have bound := k.monotone (t.mono (j.le_iff_le.mp (eq.le.trans cov)))
  refine le_trans ?_ bound
  rw [(H.meet_iff _ _).mp (t.meet s r ((J.meet_iff _ _).mpr eq))]
  apply le_iInf
  intro i
  obtain ⟨y,hy,sub⟩ := mem i
  exact (sInf_le (Set.mem_image_of_mem _ hy)).trans (lower_le sub)

theorem lower_inf {x y : L} {p q : Q} (a : x ≤ j p) (b : y ≤ j q) :
    lowerExtension j k f (x ⊓ y) = lowerExtension j k f x ⊓ lowerExtension j k f y := by
  have bd : ∀ z ∈ ({x,y} : Set L), ∃ r, z ≤ j r := by
    intro z hz
    rcases hz with rfl|h
    · exact ⟨_,a⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨_,b⟩
  simpa using t.lower_meet J H {x,y} (Set.insert_nonempty _ _) bd


/-- Assemble the action on a region from its intersections with tests. -/
noncomputable def extend (j : Q ↪o L) (k : R ↪o K) (f : Q → R) (x : L) :=
  ⨆ p, lowerExtension j k f (x ⊓ j p)

omit J H t in
theorem extend_mono (j : Q ↪o L) (k : R ↪o K) (f : Q → R) :
    Monotone (extend j k f) :=
  fun _ _ le => iSup_mono fun _ => lower_mono j k f (inf_le_inf_right _ le)

omit J H in
theorem apply (j : Q ↪o L) (k : R ↪o K) (p : Q) : extend j k f (j p) = k (f p) := by
  rw [← t.lower_apply j k p]
  exact le_antisymm (iSup_le fun _ => lower_mono j k f inf_le_left)
    (le_iSup_of_le p (lower_mono j k f (le_inf le_rfl le_rfl)))

variable (gen : GeneratedByCountableSubcovers K)
include gen

/-- This is where countable subcovers matter. Arbitrary joins need
not distribute over a meet, but a countably directed join does. -/
theorem cut (x : L) (p : Q) :
    extend j k f x ⊓ k (f p) = lowerExtension j k f (x ⊓ j p) := by
  refine le_antisymm (gen _ _ fun z hz sub => ?_)
    (le_inf (le_iSup (fun q => lowerExtension j k f (x ⊓ j q)) p) (lower_le inf_le_right))
  obtain ⟨q,lq⟩ := hz.pick J (g := fun q => lowerExtension j k f (x ⊓ j q))
    (fun _ _ le => lower_mono j k f (inf_le_inf_left _ (j.monotone le))) (sub.trans inf_le_left)
  have lp : z ≤ lowerExtension j k f (j p) := (sub.trans inf_le_right).trans
    (t.lower_apply j k _).ge
  have b := le_inf lq lp
  rw [← t.lower_inf J H (show x ⊓ j q ≤ j q from inf_le_right) le_rfl] at b
  exact b.trans (lower_mono j k f (inf_le_inf_right _ inf_le_left))

theorem coframe : IsCoframeMap (extend j k f) where
  map_bot := bot_unique (iSup_le fun p => by rw [bot_inf_eq,t.lower_bot J H])
  map_sup x y := by
    have m := extend_mono j k f
    refine le_antisymm (iSup_le fun p => ?_) (sup_le (m le_sup_left) (m le_sup_right))
    rw [inf_sup_right,t.lower_sup J H]
    exact sup_le_sup (le_iSup (fun q => lowerExtension j k f (x ⊓ j q)) p)
      (le_iSup (fun q => lowerExtension j k f (y ⊓ j q)) p)
  map_sInf S := by
    refine le_antisymm (le_sInf ?_) (gen _ _ fun z hz sub => ?_)
    · rintro _ ⟨x,hx,rfl⟩
      exact extend_mono j k f (sInf_le hx)
    obtain ⟨p,lp⟩ := hz.pick J (g := k ∘ f) (k.monotone.comp t.mono)
      (le_top.trans (t.covers H).ge)
    let U := (fun x => x ⊓ j p) '' insert ⊤ S
    have eq : sInf U = sInf S ⊓ j p := by
      refine le_antisymm (le_inf (le_sInf fun x hx => ?_) ?_) (le_sInf ?_)
      · exact (sInf_le (Set.mem_image_of_mem (fun x => x ⊓ j p)
          (Set.mem_insert_of_mem ⊤ hx))).trans inf_le_left
      · exact (sInf_le (show ⊤ ⊓ j p ∈ U from ⟨⊤,Set.mem_insert _ _,rfl⟩)).trans inf_le_right
      rintro _ ⟨x,hx,rfl⟩
      exact inf_le_inf_right _ (hx.elim (fun e => e.symm ▸ le_top) sInf_le)
    refine le_iSup_of_le p ?_
    have bd : ∀ x ∈ U, ∃ q, x ≤ j q := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨p,inf_le_right⟩
    rw [← eq,t.lower_meet J H U ((Set.insert_nonempty _ _).image _) bd]
    apply le_sInf
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    dsimp only
    rcases hx with rfl|hx
    · rw [top_inf_eq,t.lower_apply j k]
      exact lp
    rw [← t.cut J H gen]
    exact le_inf (sub.trans (sInf_le (Set.mem_image_of_mem _ hx))) lp

/-- No ambient preservation of joins is used for uniqueness. -/
theorem unique {F : L → K} (h : IsCoframeMap F) (eq : ∀ p, F (j p) = k (f p)) :
    F = extend j k f := by
  have cut (x : L) (p : Q) : F (x ⊓ j p) = lowerExtension j k f (x ⊓ j p) := by
    have e : x ⊓ j p = ⨅ q, ⨅ _ : x ⊓ j p ≤ j q, j q :=
      le_antisymm (le_iInf fun _ => le_iInf fun l => l) (J.determine p _ _ inf_le_right
        fun q l => iInf_le_of_le q (iInf_le_of_le l le_rfl))
    conv_lhs => rw [e]
    simp_rw [h.map_iInf,eq]
    rfl
  funext x
  refine le_antisymm (gen _ _ fun z hz le => ?_) (iSup_le fun p => ?_)
  · obtain ⟨p,b⟩ := hz.pick J (g := k ∘ f) (k.monotone.comp t.mono)
      (le_top.trans (t.covers H).ge)
    apply le_iSup_of_le p
    rw [← cut,h.map_inf,eq]
    exact le_inf le b
  rw [← cut]
  exact h.mono inf_le_left

theorem existsUnique : ∃! F : L → K, IsCoframeMap F ∧ ∀ p, F (j p) = k (f p) :=
  ⟨_,⟨t.coframe J H gen,t.apply j k⟩,fun _ u => t.unique J H gen u.1 u.2⟩

end TestAction

namespace TestFamily
variable (J : TestFamily j) (H : TestFamily k) {F : L → K}
    (h : IsCoframeMap F) (eq : ∀ p, F (j p) = k (f p))

include J H h eq in
theorem action (cov : LocallyCovers (k ∘ f)) : TestAction f where
  bot p bot := (H.bot_iff _).mpr (by rw [← eq,(J.bot_iff _).mp bot,h.map_bot])
  sup p q r e := (H.sup_iff _ _ _).mpr (by
    rw [← eq,(J.sup_iff _ _ _).mp e,h.map_sup,eq,eq])
  meet s r e := (H.meet_iff _ _).mpr (by
    rw [← eq,(J.meet_iff _ _).mp e,h.map_iInf]
    exact iInf_congr fun i => eq (s i))
  cover a b bd := k.le_iff_le.mp (cov _ _ fun p => by
    obtain ⟨c,e⟩ := H.inf a (f p)
    exact e.ge.trans (k.monotone (bd p c (k.le_iff_le.mp (e.le.trans inf_le_left))
      (k.le_iff_le.mp (e.le.trans inf_le_right)))))

end TestFamily
end Order
