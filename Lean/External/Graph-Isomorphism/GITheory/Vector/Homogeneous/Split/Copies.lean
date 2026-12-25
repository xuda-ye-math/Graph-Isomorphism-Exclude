module

public import GITheory.Vector.Homogeneous.Split.Simple

@[expose] public section

/-!
# Restricting the projections to one simple copy

For every coordinate, sending its value to the diagonal copy commutes
with the kernel action. Hence each block projection acts by the same
operator on every simple copy. Evaluating on the diagonal computes that
operator without choosing independent bases in the different blocks.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace Model

variable (D : Model ρ K)

def action : LinearRight F K D.U where
  act k := (D.σ k⁻¹).toLinearMap
  act_one x := by
    change D.σ (1 : K)⁻¹ x = x
    rw [inv_one,map_one]
    rfl
  act_mul g h x := by
    change D.σ (g*h)⁻¹ x = D.σ h⁻¹ (D.σ g⁻¹ x)
    rw [mul_inv_rev,map_mul]
    rfl

theorem action_simple : D.action.Simple := by
  intro U hu
  apply D.simple.invariant U
  intro k v hv
  exact hu k⁻¹ ⟨v,hv,by change D.σ (k⁻¹)⁻¹ v = _; rw [inv_inv]⟩

def diagonal : D.U →ₗ[F] V :=
  D.e.toLinearMap.comp (LinearMap.pi (fun _ => LinearMap.id))

def pull (j : Fin D.l) : V →ₗ[F] D.U :=
  (LinearMap.proj j).comp D.e.symm.toLinearMap

theorem pull_e (j : Fin D.l) (x : Fin D.l → D.U) : D.pull j (D.e x) = x j :=
  congrFun (D.e.symm_apply_apply x) j

theorem pull_diagonal (j : Fin D.l) (v : D.U) : D.pull j (D.diagonal v) = v :=
  D.pull_e j (fun _ => v)

theorem pull_ext {x y : V} (h : ∀ j, D.pull j x = D.pull j y) : x = y :=
  D.e.symm.injective (funext h)

theorem diagonal_injective : Function.Injective D.diagonal :=
  Function.LeftInverse.injective (D.pull_diagonal ⟨0,D.pos⟩)

theorem diagonal_act (k : K) (v : D.U) :
    D.diagonal (D.action.act k v) = ρ.act k.val (D.diagonal v) :=
  D.equivariant k (fun _ => v)

theorem pull_act (j : Fin D.l) (k : K) (x : V) :
    D.pull j (ρ.act k.val x) = D.action.act k (D.pull j x) := by
  obtain ⟨y,rfl⟩ := D.e.surjective x
  rw [← D.equivariant,D.pull_e,D.pull_e]
  rfl

theorem copy_intertwines (j : Fin D.l) :
    D.diagonal.comp (D.pull j) ∈ ρ.intertwiners K := by
  apply (ρ.intertwines_iff _ _).mpr
  intro g hg
  ext x
  simp only [mul_apply_eq_comp,LinearMap.comp_apply,D.pull_act j ⟨g,hg⟩,D.diagonal_act]

theorem finite [Finite V] : Finite D.U :=
  Finite.of_injective _ D.diagonal_injective

variable (S : System ρ K I)

def slice (i : I) : End F D.U :=
  (D.pull ⟨0,D.pos⟩).comp ((S.cut i).comp D.diagonal)

theorem pull_cut (i : I) (j : Fin D.l) (x : V) :
    D.pull j (S.cut i x) = D.slice S i (D.pull j x) := by
  have he := S.commute i _ (D.copy_intertwines j) x
  change S.cut i (D.diagonal (D.pull j x)) = D.diagonal (D.pull j (S.cut i x)) at he
  change _ = D.pull ⟨0,D.pos⟩ (S.cut i (D.diagonal (D.pull j x)))
  rw [he,D.pull_diagonal]

theorem cut_diagonal (i : I) (v : D.U) :
    S.cut i (D.diagonal v) = D.diagonal (D.slice S i v) := by
  apply D.pull_ext
  intro j
  rw [D.pull_cut,D.pull_diagonal,D.pull_diagonal]

theorem cut_e (i : I) (x : Fin D.l → D.U) :
    S.cut i (D.e x) = D.e (fun j => D.slice S i (x j)) := by
  apply D.pull_ext
  intro j
  rw [D.pull_cut,D.pull_e,D.pull_e]

end Model
end GI.Vector.Homogeneous.Split
