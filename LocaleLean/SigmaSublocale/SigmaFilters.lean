/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Reconstruction

/-! # Reconstructing an order from countable meet witnesses

The input poset need not have a top. Use nonempty upper sets admitting
a common lower bound inside the set for each countable subfamily. The
empty subfamily enforces nonemptiness. The whole upper set is allowed.
-/

namespace Order
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Whenever all common lower bounds lie below x, countably many
constraints already suffice. No completeness assumption on P. -/
def HasCountableMeetWitness (x : P) : Prop :=
  ∀ S : Set P, S.Nonempty → (∀ y ∈ lowerBounds S, y ≤ x) →
    ∃ T ⊆ S, T.Nonempty ∧ T.Countable ∧ ∀ y ∈ lowerBounds T, y ≤ x

/-- Upper families closed under countable refinement, ordered by reverse
inclusion. In the presence of nonempty countable meets, refinement is
equivalent to nonemptiness and closure under these meets. -/
def SigmaFilter (P : Type*) [PartialOrder P] :=
  {F : Set P // IsUpperSet F ∧
    ∀ T ⊆ F, T.Countable → ∃ p ∈ F, p ∈ lowerBounds T}

namespace SigmaFilter

instance : PartialOrder (SigmaFilter P) :=
  PartialOrder.lift (fun F : SigmaFilter P => OrderDual.toDual F.val)
    (fun _ _ h => Subtype.ext h)

theorem nonempty (F : SigmaFilter P) : F.val.Nonempty := by
  obtain ⟨x, hx, _⟩ := F.property.2 ∅ (Set.empty_subset _) Set.countable_empty
  exact ⟨x, hx⟩

def principal (p : P) : SigmaFilter P :=
  ⟨Set.Ici p, fun _ _ le hx => le_trans hx le,
    fun _ sub _ => ⟨p, le_rfl, fun _ h => sub h⟩⟩

theorem le_principal_iff {F : SigmaFilter P} {p : P} :
    F ≤ principal p ↔ p ∈ F.val :=
  ⟨fun h => h le_rfl, fun hp _ le => F.property.1 le hp⟩

def pull (e : P ≃o Q) (F : SigmaFilter Q) : SigmaFilter P := by
  refine ⟨e ⁻¹' F.val, fun _ _ le h => F.property.1 (e.monotone le) h, ?_⟩
  intro T sub ct
  obtain ⟨q, mem, le⟩ := F.property.2 _ (Set.image_subset_iff.mpr sub) (ct.image e)
  refine ⟨e.symm q, ?_, fun p hp => e.symm_apply_le.mpr (le (Set.mem_image_of_mem e hp))⟩
  change e (e.symm q) ∈ F.val
  rwa [e.apply_symm_apply]

def congr (e : P ≃o Q) : SigmaFilter P ≃o SigmaFilter Q where
  toFun := pull e.symm
  invFun := pull e
  left_inv F := Subtype.ext (Set.ext fun x => by
    change e.symm (e x) ∈ F.val ↔ _
    rw [e.symm_apply_apply])
  right_inv F := Subtype.ext (Set.ext fun x => by
    change e (e.symm x) ∈ F.val ↔ _
    rw [e.apply_symm_apply])
  map_rel_iff' := by
    intro F G
    change e.symm ⁻¹' G.val ⊆ e.symm ⁻¹' F.val ↔ G.val ⊆ F.val
    exact e.symm.surjective.preimage_subset_preimage_iff

theorem congr_principal (e : P ≃o Q) (p : P) :
    congr e (principal p) = principal (e p) :=
  Subtype.ext (Set.ext fun _ => e.le_symm_apply)

end SigmaFilter

/-- Assumptions on the larger order. The smaller order is used without
any markings or relation to P in the filter construction itself. -/
structure MeetBasis (S : Set P) : Prop where
  complete : ∀ T : Set P, T.Nonempty → ∃ p, IsGLB T p
  above : ∀ p : P, ∃ q ∈ S, p ≤ q
  determine : ∀ p r : P, (∀ q ∈ S, p ≤ q → r ≤ q) → r ≤ p
  witness : ∀ q ∈ S, HasCountableMeetWitness q
  closed : ∀ T ⊆ S, T.Nonempty → T.Countable → ∀ p, IsGLB T p → p ∈ S

namespace MeetBasis
variable {S : Set P} (h : MeetBasis S)

/-- All admissible upper tests containing p. -/
def neighborhoods (p : P) : SigmaFilter S := by
  refine ⟨{q | p ≤ q.val}, fun _ _ le hp => le_trans hp le, ?_⟩
  intro T sub ct
  rcases T.eq_empty_or_nonempty with rfl | ne
  · obtain ⟨q, mem, le⟩ := h.above p
    exact ⟨⟨q,mem⟩, le, by simp⟩
  obtain ⟨q, glb⟩ := h.complete _ (ne.image Subtype.val)
  have mem := h.closed _ (Set.image_subset_iff.mpr (fun x _ => x.property))
    (ne.image Subtype.val) (ct.image _) q glb
  refine ⟨⟨q,mem⟩, glb.2 ?_, fun x hx => glb.1 (Set.mem_image_of_mem _ hx)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

include h in
theorem le_iff (p r : P) : h.neighborhoods p ≤ h.neighborhoods r ↔ p ≤ r :=
  ⟨fun le => h.determine r p fun q mem sub =>
      le (show (⟨q,mem⟩ : S) ∈ (h.neighborhoods r).val from sub),
    fun le _ sub => le.trans sub⟩

theorem realize (F : SigmaFilter S) {p : P} (glb : IsGLB (Subtype.val '' F.val) p) :
    h.neighborhoods p = F := by
  apply Subtype.ext
  refine Set.Subset.antisymm ?_ fun x hx => glb.1 (Set.mem_image_of_mem _ hx)
  intro x le
  obtain ⟨T, sub, _, ct, cov⟩ := h.witness x x.property _ (F.nonempty.image Subtype.val)
    (fun _ b => (glb.2 b).trans le)
  let U := (Subtype.val : S → P) ⁻¹' T
  have incl : U ⊆ F.val := by
    intro y hy
    obtain ⟨z, hz, eq⟩ := sub hy
    exact Subtype.ext eq ▸ hz
  obtain ⟨y, hy, low⟩ := F.property.2 U incl (ct.preimage Subtype.val_injective)
  apply F.property.1 (show y ≤ x from cov y ?_) hy
  intro a ha
  obtain ⟨z, _, rfl⟩ := sub ha
  exact low (show z ∈ U from ha)

/-- The inverse takes the greatest lower bound of the filter. -/
noncomputable def orderIso : P ≃o SigmaFilter S :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff h.neighborhoods h.le_iff)
    fun F => by
      obtain ⟨p, glb⟩ := h.complete _ (F.nonempty.image Subtype.val)
      exact ⟨p, h.realize F glb⟩

theorem orderIso_apply (p : P) (x : S) : x ∈ (h.orderIso p).val ↔ p ≤ x.val := Iff.rfl

theorem orderIso_principal (x : S) : h.orderIso x.val = SigmaFilter.principal x := rfl

variable {T : Set Q} (k : MeetBasis T)

/-- A symmetry of the smaller orders extends canonically. -/
noncomputable def extend (e : S ≃o T) : P ≃o Q :=
  h.orderIso.trans ((SigmaFilter.congr e).trans k.orderIso.symm)

theorem extend_apply (e : S ≃o T) (x : S) : h.extend k e x.val = (e x).val := by
  apply k.orderIso.injective
  rw [extend, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply,
    orderIso_principal, orderIso_principal, SigmaFilter.congr_principal]

include h k in
theorem extend_unique (e : S ≃o T) (g : P ≃o Q)
    (mark : ∀ x : S, g x.val = (e x).val) : g = h.extend k e := by
  apply OrderIso.ext
  funext p
  apply k.orderIso.injective
  apply Subtype.ext
  ext q
  obtain ⟨x,rfl⟩ := e.surjective q
  rw [orderIso_apply, orderIso_apply, ← mark, g.le_iff_le, mark, ← h.extend_apply k e,
    OrderIso.le_iff_le]

include h in
/-- Such a basis is unique. It consists exactly of the elements with
countable meet witnesses, a property defined on P alone. -/
theorem mem_iff (p : P) : p ∈ S ↔ HasCountableMeetWitness p := by
  refine ⟨h.witness p, fun w => ?_⟩
  let U := {x | x ∈ S ∧ p ≤ x}
  obtain ⟨x, hx, le⟩ := h.above p
  have bound : ∀ y ∈ lowerBounds U, y ≤ p :=
    fun y hy => h.determine p y (fun _ mem he => hy ⟨mem,he⟩)
  obtain ⟨V, sub, ne, ct, cov⟩ := w U ⟨x, hx, le⟩ bound
  exact h.closed V (fun _ hv => (sub hv).1) ne ct p
    ⟨fun _ hv => (sub hv).2, fun _ hv => cov _ hv⟩

end MeetBasis

theorem HasCountableMeetWitness.map (e : P ≃o Q) {p : P} (h : HasCountableMeetWitness p) :
    HasCountableMeetWitness (e p) := by
  intro S ne bound
  have low : ∀ x ∈ lowerBounds (e.symm '' S), x ≤ p := by
    intro x hx
    exact e.le_iff_le.mp (bound _ fun y hy =>
      e.le_symm_apply.mp (hx (Set.mem_image_of_mem _ hy)))
  obtain ⟨T, sub, pos, ct, cov⟩ := h _ (ne.image e.symm) low
  refine ⟨e '' T, ?_, pos.image e, ct.image e, fun y hy => e.symm_apply_le.mp ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := sub hx
    rwa [e.apply_symm_apply]
  exact cov _ fun x hx => e.symm_apply_le.mpr (hy (Set.mem_image_of_mem _ hx))

namespace MeetBasis
variable {S : Set P} {T : Set Q} (h : MeetBasis S) (k : MeetBasis T)

/-- Every order isomorphism respects the recovered basis. -/
def restrict (f : P ≃o Q) : S ≃o T where
  toFun p := ⟨_, (k.mem_iff _).mpr (((h.mem_iff p).mp p.property).map f)⟩
  invFun q := ⟨_, (h.mem_iff _).mpr (((k.mem_iff q).mp q.property).map f.symm)⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le

/-- These two extension and restriction operations are inverse. -/
noncomputable def isoEquiv : (S ≃o T) ≃ (P ≃o Q) where
  toFun := h.extend k
  invFun := h.restrict k
  left_inv e := by
    apply OrderIso.ext
    exact funext fun p => Subtype.ext (h.extend_apply k e p)
  right_inv f := (h.extend_unique k _ f (fun _ => rfl)).symm

end MeetBasis
end Order
