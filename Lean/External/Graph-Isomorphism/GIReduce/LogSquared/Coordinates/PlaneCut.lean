module

public import GIReduce.LogSquared.Coordinates.PlaneWalk

@[expose] public section

/-! # Four consecutive first planes form one projector batch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

namespace Stage
variable [DecidableEq F] [Finite F] (S : Stage A)

def cut (h : 3 ≤ S.dim) := S.after (S.plane h)

theorem cut_dim (h : 3 ≤ S.dim) : (S.cut h).dim + 2 = S.dim :=
  S.after_dim _

theorem cut_walk (h : 3 ≤ S.dim) : S.cut h = S.walk 1 := by
  change S.cut h = S.step
  rw [step,dite_eq_left h]
  rfl

variable (h : 20 ≤ S.dim)

def one := S.cut (le_trans (by decide : 3 ≤ 20) h)

theorem one_bound : 18 ≤ (S.one h).dim := by
  have u : (S.one h).dim + 2 = S.dim := S.cut_dim _
  omega

def two := (S.one h).cut (le_trans (by decide : 3 ≤ 18) (S.one_bound h))

theorem two_bound : 16 ≤ (S.two h).dim := by
  have := S.one_bound h
  have u : (S.two h).dim + 2 = (S.one h).dim := (S.one h).cut_dim _
  omega

def three := (S.two h).cut (le_trans (by decide : 3 ≤ 16) (S.two_bound h))

theorem three_bound : 14 ≤ (S.three h).dim := by
  have := S.two_bound h
  have u : (S.three h).dim + 2 = (S.two h).dim := (S.two h).cut_dim _
  omega

def four := (S.three h).cut (le_trans (by decide : 3 ≤ 14) (S.three_bound h))

theorem four_walk : S.four h = S.walk 4 := by
  rw [four,cut_walk,three,cut_walk,two,cut_walk,one,cut_walk,
    ← walk_add,← walk_add,← walk_add]

theorem four_dim : (S.four h).dim + 8 = S.dim := by
  rw [four_walk]
  exact S.walk_dim 4 (by omega)

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
