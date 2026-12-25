module

public import GITheory.LogSquared.Positions.DerivedDrop
public import GITheory.Group.Linear.Scalar
public import GITheory.Group.Linear.Family.Schur

@[expose] public section

/-!
# Abelian normal subgroups of a perfect primitive group are central
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
variable [Finite V]

theorem abelian_central [Group.IsPerfect J] (hj : Linear.Primitive J)
    (A : Subgroup J) [A.Normal] [IsMulCommutative A] : A ≤ center J := by
  have := Linear.Scalar.cyclic A hj
  let u := (IsCyclic.mulAutMulEquiv A).toMonoidHom.comp
    (Simple.conjugation (MulEquiv.refl A))
  have hker : u.ker = centralizer (A : Set J) := by
    rw [← Simple.conjugation_kernel (MulEquiv.refl A)]
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact map_eq_one_iff (IsCyclic.mulAutMulEquiv A) (IsCyclic.mulAutMulEquiv A).injective
  have h : commutator J ≤ u.ker := by
    rw [commutator_def]
    apply commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    exact mul_inv_eq_one.mpr (mul_inv_eq_iff_eq_mul.mpr (mul_comm _ _))
  rw [hker,Group.IsPerfect.commutator_eq_top] at h
  exact fun a ha => mem_center_iff.mpr fun x =>
    (mem_centralizer_iff.mp (h (mem_top x)) a ha).symm

theorem irreducible_centralizer (N : Subgroup J)
    (hi : Linear.Irreducible (J.subtype.comp N.subtype)) :
    IsMulCommutative (centralizer (N : Set J)) := by
  have := hi.nontrivial
  let s : Finset Unit := {()}
  let f : ∀ _ : Unit, N →* (V ≃ₗ[E] V) := fun _ => J.subtype.comp N.subtype
  have hs : Linear.Family.Simple s f := fun U hu => hi.invariant U (hu () (by simp [s]))
  let C := Linear.Family.centralizer s f
  have hm (a : centralizer (N : Set J)) : a.val.val.toLinearMap ∈ C := by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨i,_,g,rfl⟩
    exact congrArg (fun x : J => x.val.toLinearMap)
      (mem_centralizer_iff.mp a.property _ g.property)
  apply isMulCommutative_iff.mpr
  intro a b
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact congrArg (fun z : C => z.val) (hs.field.mul_comm ⟨_,hm a⟩ ⟨_,hm b⟩)

end Test

end GI.LogSquared.Positions
end

