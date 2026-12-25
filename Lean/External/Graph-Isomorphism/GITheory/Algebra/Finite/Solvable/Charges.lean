module

public import GITheory.Algebra.Finite.Solvable.Degree

@[expose] public section

/-!
# Uniform index bound for the centralizer search

The initial centralizer acts faithfully modulo its kernel by algebra maps
on the scalar domain. Each chief extension costs at most the fourteenth
power of the growth of the central quotient. The resulting index bound
applies at every iteration.
-/

namespace GI.FiniteAlgebra.Solvable

open GI.Linear Subgroup Module
open scoped IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {H : Subgroup (V ≃ₗ[F] V)} {B : Subalgebra F (End F V)}
    {f : G →* H} {A E D : Subgroup G}

def scalarMap (Z : Subgroup H) (hb : ∀ x ∈ Z, op H x ∈ B) : Z →* B where
  toFun x := ⟨op H x.val,hb x.val x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem scalarMap_injective (Z : Subgroup H) (hb : ∀ x ∈ Z, op H x ∈ B) :
    Function.Injective (scalarMap Z hb) :=
  fun _ _ he => Subtype.ext (op_injective (congrArg Subtype.val he))

variable [Nontrivial V] [Finite V] [Finite B] [IsDomain B]
    (hb : ∀ x ∈ A.map f, op H x ∈ B)
include hb

theorem initial_index [A.Normal] (hf : Function.Surjective f) (ha : A ≤ commuteWith f A) :
    (commuteWith f A).index ≤ finrank F V := by
  have := (inferInstance : A.Normal).map f hf
  let Z := A.map f
  let C := centralizer (Z : Set H)
  have : IsMulCommutative Z := le_centralizer_iff_isMulCommutative.mp (commuteWith_image ha)
  have : IsMulCommutative (Scalar.algebra Z) :=
    Algebra.isMulCommutative_adjoin F (Scalar.pairwise Z)
  have he : Scalar.algebra Z ≤ B := Algebra.adjoin_le (by
    rintro _ ⟨x,hx,rfl⟩
    exact hb x hx)
  have : IsDomain (Scalar.algebra Z) :=
    Function.Injective.isDomain (Subalgebra.inclusion he) (Subalgebra.inclusion_injective he)
  let _ := Fintype.ofFinite (H ⧸ C)
  have hi : Function.Injective (fun q : H ⧸ C => induce Z q.out) := by
    intro q r e
    exact (Quotient.out_eq q).symm.trans
      ((QuotientGroup.eq.mpr (induce_faithful Z e)).trans (Quotient.out_eq r))
  have hc := ((linearIndependent_algHom_toLinearMap F (Scalar.algebra Z) (Scalar.algebra Z)).comp _
    hi).fintype_card_le_finrank
  rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at hc
  rw [commuteWith,index_comap_of_surjective _ hf,index_eq_card,Nat.card_eq_fintype_card]
  exact hc.trans ((LinearMap.finrank_le_finrank_of_injective
    (f := (Subalgebra.inclusion he).toLinearMap) (Subalgebra.inclusion_injective he)).trans
      (dimension_le B))

theorem bounded_index (L : Layer f A E) (hc : (commuteWith f E).index ≤
    finrank F V * (A.relIndex E)^14) :
    (commuteWith f E).index ≤ (finrank F V)^29 := by
  apply hc.trans
  have he := L.degree hb
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 14)).trans
  rw [← pow_mul,pow_succ' _ 28]

omit [Nontrivial V] [Finite B] in
theorem next_index [IsMulCommutative B] [Group.IsSolvable H] [A.Normal] [E.Normal] [D.Normal]
    (hf : Function.Surjective f) (L : Layer f A E) (M : Layer f A D) (hd : ChiefStep A D)
    (h : D ≤ commuteWith f E) (hc : (commuteWith f E).index ≤ finrank F V * (A.relIndex E)^14) :
    (commuteWith f (E ⊔ D)).index ≤ finrank F V * (A.relIndex (E ⊔ D))^14 :=
  L.index_join M h hf (scalarMap _ hb) (scalarMap_injective _ hb) hd _ hc

end GI.FiniteAlgebra.Solvable
