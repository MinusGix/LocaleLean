/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Integration.Clopen
import LocaleLean.Congruence.Frame

/-!
# σ-sublocale specialization of `Clopen`

The generic `Clopen X` specializes to the "clopen σ-sublocales" on
`X := SigmaSublocale α`: pairs `(closedSub a, openSub a)` are already known to
be complementary (`closedSub_isCompl_openSub`), so they package as
`Clopen (SigmaSublocale α)` values.

We also note that the existing `BooleanSub α` in `Congruence/Frame.lean` has
the same data shape as `Clopen (SigmaSublocale α)`. A full unification is
deferred; for now `Clopen` is the preferred API for pointfree integration
(Arc B in `ROADMAP_INTEGRATION.md`), while `BooleanSub` remains for Manuell's
§2.7 work.
-/

namespace LocaleLean
namespace Integration
namespace Clopen

open SigmaSublocale

variable {α : Type*} [SigmaFrame α]

/-- `closedSub a` as a clopen σ-sublocale, paired with `openSub a` as its
complement. -/
def ofClosedSub (a : α) : Clopen (SigmaSublocale α) :=
  ⟨closedSub a, openSub a, closedSub_isCompl_openSub a⟩

/-- `openSub a` as a clopen σ-sublocale, paired with `closedSub a` as its
complement. -/
def ofOpenSub (a : α) : Clopen (SigmaSublocale α) :=
  ⟨openSub a, closedSub a, openSub_isCompl_closedSub a⟩

@[simp] theorem ofClosedSub_elt (a : α) : (ofClosedSub a).elt = closedSub a := rfl
@[simp] theorem ofClosedSub_compl (a : α) : (ofClosedSub a).compl = openSub a := rfl
@[simp] theorem ofOpenSub_elt (a : α) : (ofOpenSub a).elt = openSub a := rfl
@[simp] theorem ofOpenSub_compl (a : α) : (ofOpenSub a).compl = closedSub a := rfl

@[simp] theorem ofClosedSub_compl_eq (a : α) : (ofClosedSub a)ᶜ = ofOpenSub a := rfl
@[simp] theorem ofOpenSub_compl_eq (a : α) : (ofOpenSub a)ᶜ = ofClosedSub a := rfl

end Clopen
end Integration
end LocaleLean
