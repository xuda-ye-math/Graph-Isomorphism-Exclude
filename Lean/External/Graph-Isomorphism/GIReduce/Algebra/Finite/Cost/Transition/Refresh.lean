module

public import GIReduce.Algebra.Finite.Cost.Transition.Shift

@[expose] public section

/-!
# Restricting generator matrices to a new subgroup

Recover at most one matrix for each new generator using the old
basis and the old source action. For an affine job the same
computation on homogeneous matrices recovers both parts.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex Module
open Arithmetic (Square)

variable {G X F : Type*} [Group G] [Field F] [DecidableEq F] [Fintype X] {n : ℕ}

def refresh (xs : List X) (ps : List (G × Square F n))
    (h : Valid (Fintype.card X) ps) :
    List G → Query (Refined G X F) (List (G × Square F n))
  | [] => .done []
  | z::zs => (right (load (Fintype.card X) ps h)).bind fun ys =>
      (recoverMatrix xs ys z).bind fun M =>
      (refresh xs ps h zs).bind fun vs => .done ((z,M)::vs)

variable {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq G] [DecidableEq X]
    (b : Basis (Fin n) F V) (ρ : LinearRight F G V) (π : RightAction G X)
    (xs : List X) (hf : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    (s : List G) (hs : listGroup s = ⊤)

include hf hx hs

theorem refresh_spec (zs : List G) :
    Uses (both π F) (refresh xs (input b ρ s) (valid b ρ π hf s) zs)
      (input b ρ zs) (zs.length * applyUnits (Fintype.card X) xs.length s.length n) := by
  induction zs with
  | nil => exact Uses.ret _ _ _
  | cons z zs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,refresh,applyUnits,Nat.add_assoc]
    have hz : z ∈ listGroup s := by rw [hs]; exact Subgroup.mem_top _
    refine ((load_spec b ρ s (valid b ρ π hf s)).right _).bind ?_
    rw [Nat.add_assoc]
    refine (recoverMatrix_spec b ρ π xs hf hx s le_rfl le_rfl z hz).bind ?_
    exact ((ih.relax (Nat.le_add_left _ _)).thenRet (fun vs => (z,matrix b ρ z)::vs))

theorem refresh_affine (f : G → V) (hc : ρ.Cocycle f) (zs : List G) :
    Uses (both π F)
      (refresh xs (affineInput b ρ f s) (validAffine b ρ f hc π hf s) zs)
      (affineInput b ρ f zs)
      (zs.length * applyUnits (Fintype.card X) xs.length s.length (n+1)) := by
  suffices ∀ ps, ps = input (augmented b) (ρ.homogenize f hc) s → ∀ h,
      Uses (both π F) (refresh xs ps h zs) (affineInput b ρ f zs)
        (zs.length * applyUnits (Fintype.card X) xs.length s.length (n+1)) from
    this _ (affineInput_eq b ρ f hc s) _
  rintro _ rfl h
  rw [affineInput_eq b ρ f hc]
  exact refresh_spec (augmented b) (ρ.homogenize f hc) π xs hf hx s hs zs

end GI.FiniteAlgebra.ActionProgram
