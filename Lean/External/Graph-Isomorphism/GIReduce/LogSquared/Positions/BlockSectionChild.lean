module

public import GIReduce.LogSquared.Positions.BlockSubgroup

@[expose] public section

/-!
# Packaging the section line as a concrete mixed child with scalar coefficients
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

namespace Lifts
variable (D : Lifts k G p)

variable [Algebra k A] [IsScalarTower k A Z]

open BudgetTest MulOpposite

abbrev scalars (k W : Type) [Field k] [AddCommGroup W] [Module k W] :=
  (⊥ : Subalgebra k (RowEnd k W))

theorem acts_scalar {W : Type} [AddCommGroup W] [Module k W] (c : scalars k W) :
    ∃ a : k, ∀ w : W, op c • w = a • w := by
  obtain ⟨a,ha⟩ := Algebra.mem_bot.mp c.property
  refine ⟨a, fun w => ?_⟩
  change c.val.unop w = _
  rw [← ha, Algebra.algebraMap_eq_smul_one]
  rfl

def ofLinear {W : Type} [AddCommGroup W] [Module k W] (ρ : LinearRight k G W)
    (x y : W) : Child k G W where
  B := scalars k W
  D :=
    { action := projective ρ
      one := ρ.act_one
      commutes := by
        intro g v c
        obtain ⟨a,ha⟩ := acts_scalar c
        rw [ha,ha,map_smul] }
  source := x
  target := y

theorem necessary {W : Type} [AddCommGroup W] [Module k W] (ρ : LinearRight k G W)
    (x y : W) (g : G) (h : g ∈ (ofLinear ρ x y).solutions) :
    ∃ a : k, a • ρ.act g x = y := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,ha⟩ := acts_scalar u.val
  exact ⟨a,(ha (ρ.act g x)).symm.trans hu⟩

theorem sufficient {W : Type} [AddCommGroup W] [Module k W] (ρ : LinearRight k G W)
    (x y : W) (g : G) (h : ρ.act g x = y) : g ∈ (ofLinear ρ x y).solutions := by
  refine ⟨1,?_⟩
  rw [Context.move_apply, Units.val_one, op_one, one_smul]
  exact h

def child (s t : Split p) : Child k G ((V →ₗ[A] p.ker) × k) :=
  ofLinear (D.homogeneous s) (0,1) (shift t s,1)

theorem child_exact (s t : Split p) :
    (D.child s t).solutions = D.task s t := by
  ext g
  rw [D.task_iff, ← D.translation]
  constructor
  · intro h
    obtain ⟨a,hu⟩ := necessary (D.homogeneous s) (0,1) (shift t s,1) g h
    rw [D.homogeneous_apply] at hu
    have he : a*1 = 1 := congrArg Prod.snd hu
    rw [mul_one] at he
    rw [he,one_smul] at hu
    exact congrArg Prod.fst hu
  · intro he
    apply sufficient (D.homogeneous s) (0,1) (shift t s,1) g
    rw [D.homogeneous_apply,he]

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

