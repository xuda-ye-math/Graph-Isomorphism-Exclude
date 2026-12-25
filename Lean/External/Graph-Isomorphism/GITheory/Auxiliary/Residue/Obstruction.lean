module

public import GITheory.Auxiliary.Residue.Radical

@[expose] public section

/-!
# A forced left ideal that is not two-sided

If the radical image were two-sided, it would be a central summand
of the ambient semisimple algebra. Its central idempotent would then
belong to both coefficient algebras, so right multiplication by it
would commute with the whole generated algebra. Nakayama's lemma
excludes that projection.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable [Finite M]

theorem first_le : algebra E.coeff ≤ (E.rule B u).subject := by
  intro t ht
  exact Algebra.subset_adjoin ⟨(⟨t,ht⟩,0),add_zero _⟩

theorem second_le : algebra B.coeff ≤ (E.rule B u).subject := by
  intro t ht
  exact Algebra.subset_adjoin ⟨(0,⟨t,ht⟩),zero_add _⟩

theorem right_commutes {e : M} (ha : e ∈ E.coeff) (hb : e ∈ B.coeff) :
    ∀ a ∈ (E.rule B u).subject, a*LinearMap.mulRight F e = LinearMap.mulRight F e*a := by
  have h : (E.rule B u).subject ≤
      Subalgebra.centralizer F ({LinearMap.mulRight F e} : Set (End F M)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨p,q⟩,rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ rfl
    apply LinearMap.ext
    intro x
    change (p.val x+q.val x)*e = p.val (x*e) + q.val (x*e)
    rw [add_mul,(criterion _).mp p.property x e ha,(criterion _).mp q.property x e hb]
  exact fun _ hx => (((Subalgebra.mem_centralizer_iff F).mp (h hx)) _ rfl).symm

def obstruction : Ideal M where
  carrier := Radical.space (E.rule B u).subject
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a _ hx := Radical.invariant _ (E.first_le B u (contains E.coeff a)) hx

variable [IsSemisimpleRing E.coeff] [IsSemisimpleRing B.coeff] [IsSemisimpleRing M]

theorem not_right (hr : Ring.jacobson (E.rule B u).subject ≠ ⊥) :
    ∃ x ∈ Radical.space (E.rule B u).subject, ∃ y : M,
      x*y ∉ Radical.space (E.rule B u).subject := by
  by_contra! h
  have : (E.obstruction B u).IsTwoSided := ⟨fun b ha => h _ ha b⟩
  obtain ⟨e,hi,hc,he⟩ := Parts.central_ideal (E.obstruction B u)
  have hem (x : M) : x*e ∈ E.obstruction B u := (he _).mpr (by rw [mul_assoc,hi.eq])
  have stable (t : End F M) (ht : t ∈ (E.rule B u).subject) (x : M) :
      t (x*e)*e = t (x*e) := (he _).mp (Radical.invariant _ ht (hem x))
  have ha := Commutant.invariant E.coeff hi hc (fun t ht => stable t (E.first_le B u ht))
  have hb := Commutant.invariant B.coeff hi hc (fun t ht => stable t (E.second_le B u ht))
  exact Radical.no_projection _ hr (LinearMap.mulRight F e) hem
    (fun _ hx => (he _).mp hx) (E.right_commutes B u ha hb)

end Family

end GI.Auxiliary.Residue
