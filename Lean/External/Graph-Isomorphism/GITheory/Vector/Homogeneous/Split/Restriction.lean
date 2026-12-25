module

public import GITheory.Vector.Homogeneous.Split.Copies

@[expose] public section

/-!
# Simple block modules and their exact degree

Restriction to the diagonal copy preserves nonzero projections,
orthogonality and movement. Thus the original kernel is transitive on
the blocks and the stabilizer in that kernel acts simply on one slice.
The full block is the original number of copies of this simple slice.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace Model

variable (D : Model ρ K) (S : System ρ K I)

def restriction : Partition D.action I where
  τ := S.τ.comap K.subtype
  cut := D.slice S
  nonzero i := by
    intro hz
    apply S.nonzero i
    apply LinearMap.ext
    intro x
    apply D.pull_ext
    intro j
    rw [D.pull_cut,hz,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  fixed i x := by
    apply D.diagonal_injective
    rw [← D.cut_diagonal,← D.cut_diagonal,S.fixed]
  orthogonal i j h x := by
    apply D.diagonal_injective
    rw [← D.cut_diagonal,← D.cut_diagonal,S.orthogonal i j h,map_zero]
  separate x y h := by
    apply D.diagonal_injective
    apply S.separate
    intro i
    rw [D.cut_diagonal,D.cut_diagonal,h i]
  move i k x := by
    apply D.diagonal_injective
    rw [← D.cut_diagonal,D.diagonal_act,D.diagonal_act,← D.cut_diagonal]
    exact S.move i k.val _

include D in
theorem transitive : (S.τ.comap K.subtype).Transitive :=
  (D.restriction S).transitive D.action_simple

abbrev piece (i : I) := (D.restriction S).W i

theorem slice_fixed (i : I) (x : D.piece S i) : D.slice S i x.val = x.val :=
  (D.restriction S).fixed_of_mem x.property

theorem pull_mem (i : I) (j : Fin D.l) (x : S.toPartition.W i) :
    D.pull j x.val ∈ D.piece S i := by
  apply ((D.restriction S).mem_iff _ _).mpr
  change D.slice S i (D.pull j x.val) = _
  rw [← D.pull_cut,S.fixed_of_mem x.property]

def equivalence (i : I) : (Fin D.l → D.piece S i) ≃ₗ[F] S.toPartition.W i where
  toFun v := ⟨D.e (fun j => (v j).val),by
    apply (S.mem_iff _ _).mpr
    rw [D.cut_e]
    exact congrArg D.e (funext fun j => D.slice_fixed S i (v j))⟩
  invFun x j := ⟨D.pull j x.val,D.pull_mem S i j x⟩
  left_inv v := funext (fun j => Subtype.ext (D.pull_e j (fun r => (v r).val)))
  right_inv x := Subtype.ext (D.e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add D.e (fun j => (x j).val) (fun j => (y j).val))
  map_smul' c x := Subtype.ext (map_smul D.e c (fun j => (x j).val))

theorem equivalence_val (i : I) (v : Fin D.l → D.piece S i) :
    (D.equivalence S i v).val = D.e (fun j => (v j).val) := rfl

theorem irreducible (i : I) :
    GI.Linear.Irreducible ((D.restriction S).blockAction i).left :=
  (D.restriction S).block_irreducible D.action_simple i

def degree (i : I) := finrank F (D.piece S i)

variable [Finite V]

theorem degree_pos (i : I) : 0 < D.degree S i := by
  have := D.finite
  exact Module.finrank_pos_iff.mpr ((D.restriction S).nontrivial i)

theorem column_rank (i : I) : finrank F (S.toPartition.W i) = D.l * D.degree S i := by
  have := D.finite
  rw [← (D.equivalence S i).finrank_eq,finrank_pi_fintype]
  simp [degree]

variable [Fintype I]

theorem dimension (i : I) : finrank F D.U = Fintype.card I * D.degree S i := by
  have := D.finite
  exact (D.restriction S).dimension_eq (D.transitive S) i

theorem degree_eq (i : I) : D.degree S i = finrank F D.U / Fintype.card I := by
  have : Nonempty I := ⟨i⟩
  rw [D.dimension S i,Nat.mul_div_cancel_left _ Fintype.card_pos]

theorem smaller (hb : 2 ≤ Fintype.card I) (i : I) : D.degree S i < finrank F D.U := by
  rw [D.dimension S i]
  exact lt_of_lt_of_le (show D.degree S i < 2 * D.degree S i by have := D.degree_pos S i; omega)
    (Nat.mul_le_mul_right _ hb)

end Model
end GI.Vector.Homogeneous.Split
