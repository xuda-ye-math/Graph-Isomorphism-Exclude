module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Family

@[expose] public section

/-!
# Numbering a separating family

The permutations and the genuine linear transitions are transported
with the same bijection. The stabilizer on either index set has
exactly the same preimage in the original group.
-/

noncomputable section

namespace GI.Vector.Coordinates.Family

open GI.FiniteAlgebra

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} (A : Family ρ) {J : Type} [Fintype J] (e : J ≃ A.I)

omit [Fintype J] in
def relabel : RightAction G J where
  act j g := e.symm (A.labels.act (e j) g)
  act_one j := by rw [A.labels.act_one,e.symm_apply_apply]
  act_mul j g h := by rw [e.apply_symm_apply,A.labels.act_mul]

omit [Fintype J] in
theorem relabel_eq (j : J) (g : G) :
    e ((A.relabel e).act j g) = A.labels.act (e j) g :=
  e.apply_symm_apply _

abbrev reindex : Family ρ where
  I := J
  labels := A.relabel e
  W j := A.W (e j)
  q j := A.q (e j)
  onto j := A.onto (e j)
  joint := by
    intro x y h
    apply A.joint
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  carry j g v h := by rw [A.relabel_eq]; exact A.carry _ _ _ h

omit [Fintype J] in
theorem stab_eq (j : J) :
    (A.relabel e).stabilizer j = A.labels.stabilizer (e j) := by
  ext g
  rw [RightAction.mem_stabilizer,RightAction.mem_stabilizer,← A.relabel_eq e,
    e.injective.eq_iff]

omit [Fintype J] in
def stabilizer (j : J) :
    (A.relabel e).stabilizer j ≃* A.labels.stabilizer (e j) :=
  MulEquiv.subgroupCongr (A.stab_eq e j)

theorem fixed_reindex (j : J) (g : (A.relabel e).stabilizer j) (v : A.W (e j)) :
    ((A.reindex e).fixed j).act g v = (A.fixed (e j)).act (A.stabilizer e j g) v := by
  obtain ⟨x,rfl⟩ := A.onto _ v
  exact ((A.reindex e).fixed_eq g x).trans (A.fixed_eq (A.stabilizer e j g) x).symm

def numbering := (Fintype.equivFin A.I).symm

abbrev numbered := A.reindex A.numbering

end GI.Vector.Coordinates.Family
