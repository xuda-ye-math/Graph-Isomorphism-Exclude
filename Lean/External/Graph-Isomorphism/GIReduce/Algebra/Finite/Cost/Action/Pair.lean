module

public import GIReduce.Algebra.Finite.Cost.Action.Matrix
public import GIReduce.Algebra.Finite.Cost.Action.Units

@[expose] public section

/-!
# Refining a paired sift to source-group and scalar requests

All point operations use the permutation cover. Only multiplication
and comparison need work on the stored matrices.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex PermutationProgram
open Arithmetic (Square Exact runExact product productUnits product_spec matchUnits matchUnits_spec)

variable {F G X : Type*} [Field F] [DecidableEq F] {n : ℕ}

abbrev Refined (G X F : Type*) [Field F] [DecidableEq F] :=
  Duplex.Reply (PermutationProgram.Reply (G := G) (X := X)) (Exact F)

def resolve : ∀ q : Op (G × (Square F n)ˣ) X, Query (Refined G X F) (Reply q)
  | .mul g h => (left (mul g.1 h.1)).bind fun p =>
      (right (product g.2 h.2)).bind fun m => .done ⟨(p,m)⟩
  | .inv g => (left (inv g.1)).bind fun p => .done ⟨(p,g.2⁻¹)⟩
  | .act x g => (left (act x g.1)).bind fun y => .done ⟨y⟩
  | .same x y => (left (same x y)).bind fun b => .done ⟨b⟩
  | .equal g h => (left (equal g.1 h.1)).bind fun a =>
      (right (matchUnits g.2 h.2)).bind fun b => .done ⟨a && b⟩

def rate (n : ℕ) := 1 + (productUnits n + n*n)

variable [Group G] [DecidableEq G] [DecidableEq X] (π : RightAction G X)

def both (π : RightAction G X) (F : Type*) [Field F] [DecidableEq F] :=
  Duplex.service (PermutationProgram.service π) (runExact F)

private theorem from_left {α : Type*} {z : Plan G X α} {x : α} {k : ℕ}
    (hz : Computes π z x k) :
    Uses (both π F) (left z) x k :=
  Uses.left ⟨hz.run,hz.bound⟩ _

theorem resolve_spec (q : Op (G × (Square F n)ˣ) X) :
    Uses (both π F) (resolve q)
      (PermutationProgram.service (sourceAction π (Square F n)ˣ) q) (rate n) := by
  cases q with
  | mul g h =>
    refine (from_left π (Computes.mul π g.1 h.1)).bind ?_
    refine (((product_spec g.2 h.2).right _).relax (Nat.le_add_right _ _)).bind (b := 0) ?_
    exact Uses.ret _ _ _
  | inv g =>
    refine (from_left π (Computes.inv π g.1)).bind ?_
    exact Uses.ret _ _ _
  | act x g =>
    refine (from_left π (Computes.act π x g.1)).bind ?_
    exact Uses.ret _ _ _
  | same x y =>
    refine (from_left π (Computes.same π x y)).bind ?_
    exact Uses.ret _ _ _
  | equal g h =>
    refine (from_left π (Computes.equal π g.1 h.1)).bind ?_
    refine (((matchUnits_spec g.2 h.2).right _).relax (Nat.le_add_left _ _)).bind (b := 0) ?_
    refine (Uses.ret _ _ _).replace ?_
    change ULift.up (decide (g.1=h.1) && decide (g.2=h.2)) = ULift.up (decide (g=h))
    congr 1

end GI.FiniteAlgebra.ActionProgram
