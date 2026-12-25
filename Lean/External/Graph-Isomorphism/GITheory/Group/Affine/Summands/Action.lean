module

public import GITheory.Group.Affine.Summands.Size

@[expose] public section

/-!
# An affine action on the disjoint union of linear summands

An affine element transports the linear coordinate to the new summand
and translates it by the corresponding component of its shift.
-/

namespace GI.Affine

open GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Chart (G : Type*) [Group G] (H : Subgroup (V ≃ₗ[K] V)) where
  linear : G →* H
  shift : G → V
  cocycle : ∀ g h, shift (g*h) = shift g + (linear g).val (shift h)
  faithful : ∀ g, linear g = 1 → shift g = 0 → g = 1

namespace Chart

variable {G : Type*} [Group G] {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ}
    (A : Chart G H) {B : Blocks H t} (E : B.Explicit)

theorem shift_one : A.shift 1 = 0 := by
  have he := A.cocycle 1 1
  rw [one_mul,map_one] at he
  exact (left_eq_add.mp he : A.shift 1 = 0)

def outer (B : Blocks H t) : RightAction G (Fin t) :=
  RightAction.ofPerm (B.perm.comp A.linear)

def move (g : G) (x : B.Tagged) : B.Tagged :=
  let a := A.linear g
  let i := B.perm a x.fst
  ⟨i,E.compute i (A.shift g) + ⟨_,B.move a x.fst x.snd⟩⟩

theorem first (g : G) (x : B.Tagged) : (A.move E g x).fst = B.perm (A.linear g) x.fst := rfl

theorem second (g : G) (x : B.Tagged) :
    (A.move E g x).snd.val =
      (B.project (B.perm (A.linear g) x.fst) (A.shift g)).val + (A.linear g).val x.snd.val := by
  simp only [move,E.correct]
  rfl

theorem move_one (x : B.Tagged) : A.move E 1 x = x := by
  apply B.tagged_ext
  · rw [A.first,map_one,map_one]
    rfl
  rw [A.second,A.shift_one,map_zero,Submodule.coe_zero,zero_add,map_one]
  rfl

theorem move_mul (g h : G) (x : B.Tagged) :
    A.move E (g*h) x = A.move E g (A.move E h x) := by
  apply B.tagged_ext
  · rw [A.first,A.first,A.first,map_mul,map_mul,Equiv.Perm.mul_apply]
  rw [A.second,A.second,A.second,A.first,map_mul,map_mul,Equiv.Perm.mul_apply,A.cocycle,
    map_add,Submodule.coe_add,B.project_move,map_add,add_assoc]
  rfl

def action : RightAction G B.Tagged where
  act x g := A.move E g⁻¹ x
  act_one x := by rw [inv_one,A.move_one]
  act_mul x g h := by rw [mul_inv_rev,A.move_mul]

theorem action_first (x : B.Tagged) (g : G) :
    ((A.action E).act x g).fst = (A.outer B).act x.fst g := by
  change B.perm (A.linear g⁻¹) x.fst = (B.perm (A.linear g))⁻¹ x.fst
  rw [map_inv,map_inv]

theorem kernel (g : G) (he : ∀ x, A.move E g x = x) : g = 1 := by
  have ho (i : Fin t) : B.perm (A.linear g) i = i :=
    congrArg Sigma.fst (he ⟨i,0⟩)
  have hz (i : Fin t) : B.project i (A.shift g) = 0 := by
    let x : B.Tagged := ⟨i,0⟩
    have hh := A.second E g x
    rw [he] at hh
    change 0 = (B.project (B.perm (A.linear g) i) (A.shift g)).val + (A.linear g).val 0 at hh
    rw [ho,map_zero,add_zero] at hh
    exact Subtype.ext hh.symm
  have hs : A.shift g = 0 := by
    apply B.coordinates.injective
    rw [map_zero]
    exact funext hz
  apply A.faithful g _ hs
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := B.sum.surjective y
  change (A.linear g).val (∑ i, (z i).val) = ∑ i, (z i).val
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := A.second E g ⟨i,z i⟩
  rw [he,hs,map_zero,Submodule.coe_zero,zero_add] at hh
  exact hh.symm

end Chart
end GI.Affine
