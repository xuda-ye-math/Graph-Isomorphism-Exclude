module

public import GITheory.Bound.Enlarge.Base

@[expose] public section

/-!
# Restricting a top-kernel element to one row

The restriction is an explicit permutation, with the inverse
computed by the restriction of the inverse element. On the
enlarged kernel every such patch has a lift.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I X : Type*} [Group G] [Group Q] (P : Projection G Q I X)

theorem stays (g : P.top.ker) (x : X) : P.owner (P.points g.val x) = P.owner x := by
  rw [P.moves,show P.top g.val = 1 from g.property,map_one,Equiv.Perm.one_apply]

variable [DecidableEq I] (i : I)

def piece (g : P.top.ker) (x : X) := if P.owner x = i then P.points g.val x else x

theorem piece_one (x : X) : P.piece i 1 x = x := by
  simp only [piece,Subgroup.coe_one,map_one,Equiv.Perm.one_apply,ite_self]

theorem piece_mul (g h : P.top.ker) (x : X) :
    P.piece i (g*h) x = P.piece i g (P.piece i h x) := by
  by_cases he : P.owner x = i
  · simp only [piece,ite_eq_left he,Subgroup.coe_mul,map_mul,Equiv.Perm.mul_apply,P.stays]
  simp only [piece,ite_eq_right he]

def cut : P.top.ker →* Equiv.Perm X where
  toFun g := {
    toFun := P.piece i g
    invFun := P.piece i g⁻¹
    left_inv := fun x => by rw [← P.piece_mul,inv_mul_cancel,P.piece_one]
    right_inv := fun x => by rw [← P.piece_mul,mul_inv_cancel,P.piece_one]
  }
  map_one' := Equiv.Perm.ext (P.piece_one i)
  map_mul' g h := Equiv.Perm.ext (P.piece_mul i g h)

theorem cut_inside (g : P.top.ker) {x : X} (h : P.owner x = i) :
    P.cut i g x = P.points g.val x := ite_eq_left h

theorem cut_outside (g : P.top.ker) {x : X} (h : P.owner x ≠ i) :
    P.cut i g x = x := ite_eq_right h

theorem admissible (g : P.read.ker) : ((1,P.enlarged.cut i g) : Q × Equiv.Perm X) ∈ P.hull := by
  intro j
  by_cases hj : j = i
  · subst j
    obtain ⟨u,ht,he⟩ := P.replay g.val i
    exact ⟨u,ht.trans g.property,fun x hx =>
      (he x hx).trans (P.enlarged.cut_inside i g hx).symm⟩
  exact ⟨1,map_one _,fun x hx => by
    rw [map_one,Equiv.Perm.one_apply]
    exact (P.enlarged.cut_outside i g (hx ▸ hj)).symm⟩

def patch : P.read.ker →* P.read.ker where
  toFun g := ⟨⟨_,P.admissible i g⟩,rfl⟩
  map_one' := Subtype.ext (P.ext rfl (Equiv.Perm.ext_iff.mp (P.enlarged.cut i).map_one))
  map_mul' g h := Subtype.ext (P.ext (by change (1 : Q) = 1*1; rw [one_mul])
    (Equiv.Perm.ext_iff.mp ((P.enlarged.cut i).map_mul g h)))

theorem patch_inside (g : P.read.ker) {x : X} (h : P.owner x = i) :
    P.value (P.patch i g).val x = P.value g.val x := P.enlarged.cut_inside i g h

theorem patch_outside (g : P.read.ker) {x : X} (h : P.owner x ≠ i) :
    P.value (P.patch i g).val x = x := P.enlarged.cut_outside i g h

end GI.Faithful.Linked.Projection
