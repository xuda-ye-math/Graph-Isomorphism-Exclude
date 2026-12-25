module

public import GIReduce.Algebra.Finite.Cost.Action.Affine
public import GIReduce.Algebra.Finite.Cost.Bounds.Frame

@[expose] public section

/-!
# Pulling targets back along a coset representative

One inverse in the permutation cover suffices for a whole row
list. For a cocycle, use the inverse affine action on the target
itself. This avoids separately evaluating the displacement and
the inverse linear action.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex
open Arithmetic (Square)
open Module Dispatch

variable {G X F : Type*} [Group G] [Fintype X] [Field F] [DecidableEq F] {n : ℕ}

def move (xs : List X) (ps : List (G × Square F n))
    (h : Valid (Fintype.card X) ps) (g : G) :
    List (Fin n → F) → Query (Refined G X F) (List (Fin n → F))
  | [] => .done []
  | v::vs => (applyForward xs ps h g v).bind fun a =>
      (move xs ps h g vs).bind fun as => .done (a::as)

def pullRows (xs : List X) (ps : List (G × Square F n))
    (h : Valid (Fintype.card X) ps) (w : G) (vs : List (Fin n → F)) :
    Query (Refined G X F) (List (Fin n → F)) :=
  (left (PermutationProgram.inv w)).bind fun g => move xs ps h g vs

def pullAffine (xs : List X) (ps : List (G × Square F (n+1)))
    (h : Valid (Fintype.card X) ps) (w : G) (v : Fin n → F) :
    Query (Refined G X F) (Fin n → F) :=
  (left (PermutationProgram.inv w)).bind fun g => applyAffine xs ps h g v

variable [DecidableEq G] [DecidableEq X] (π : RightAction G X)

omit [Fintype X] in
theorem inverse_spec (w : G) :
    Uses (both π F) (left (PermutationProgram.inv w)) w⁻¹ 1 := by
  have u := PermutationProgram.Computes.inv π w
  exact Uses.left ⟨u.run,u.bound⟩ _

variable {V : Type*} [AddCommGroup V] [Module F V] (b : Basis (Fin n) F V)
    (ρ : LinearRight F G V) (xs : List X) (hf : Function.Injective π.toPerm)
    (hx : ∀ x, x ∈ xs) (s : List G)

def cols (vs : List V) : List (Fin n → F) := vs.map (fun v i => b.repr v i)

include hf hx in
theorem move_spec (g : G) (hg : g ∈ listGroup s) (vs : List V) :
    Uses (both π F) (move xs (input b ρ s) (valid b ρ π hf s) g (cols b vs))
      (cols b (vs.map (ρ.act g)))
      (vs.length * applyUnits (Fintype.card X) xs.length s.length n) := by
  induction vs with
  | nil => exact Uses.ret _ _ _
  | cons v vs ih =>
    simp only [List.length_cons,Nat.succ_mul,cols,List.map_cons,move]
    rw [Nat.add_comm]
    refine (applyForward_spec b ρ π xs hf hx s g hg v).bind ?_
    exact ih.thenRet _

end GI.FiniteAlgebra.ActionProgram
