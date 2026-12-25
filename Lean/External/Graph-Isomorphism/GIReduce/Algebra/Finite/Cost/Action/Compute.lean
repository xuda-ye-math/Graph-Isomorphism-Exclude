module

public import GIReduce.Algebra.Finite.Cost.Action.Seed
public import GIReduce.Algebra.Finite.Cost.Power.Permutation

@[expose] public section

/-!
# Computing a linear image from the forward generator matrices

The solver takes a point base, forward generator matrices, one
group element and a coordinate column. It requests only elementary
operations on the source permutation group and scalar arithmetic.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex Module Dispatch.Cost.Power
open Arithmetic (Square productUnits)

variable {F G V X : Type*} [Field F] [DecidableEq F] {n : ℕ} [Fintype X]

def applyForward [Group G] (xs : List X) (ps : List (G × Square F n))
    (h : Valid (Fintype.card X) ps) (g : G) (v : Fin n → F) :
    Query (Refined G X F) (Fin n → F) :=
  (right (load (Fintype.card X) ps h)).bind fun pairs => applyMatrix xs pairs g v

def applyUnits (d k a n : ℕ) :=
  loadUnits d a n + (matrixUnits d k a n + n*(n*2))

theorem applyUnits_power {A d k a n : ℕ} (h : 16 ≤ A) (hd : d ≤ A)
    (hk : k ≤ A) (ha : a ≤ A) (hn : n ≤ A) :
    applyUnits d k a n ≤ A^35 := by
  let B : Base := ⟨A,h⟩
  let _ := small (B := B) hd
  let _ := small (B := B) hk
  let _ := small (B := B) ha
  let _ := small (B := B) hn
  suffices Bound B (applyUnits d k a n) 35 from this.bound
  unfold applyUnits loadUnits matrixUnits rate productUnits
  infer_instance

variable [Group G] [DecidableEq G] [DecidableEq X] [AddCommGroup V] [Module F V]
    (b : Basis (Fin n) F V) (ρ : LinearRight F G V)
    (π : RightAction G X) (xs : List X) (hf : Function.Injective π.toPerm)
    (hx : ∀ x, x ∈ xs) (s : List G)

include hf hx

theorem applyForward_spec (g : G) (hg : g ∈ listGroup s) (v : V) :
    Uses (both π F) (applyForward xs (input b ρ s) (valid b ρ π hf s) g (b.repr v))
      (fun i => b.repr (ρ.act g v) i) (applyUnits (Fintype.card X) xs.length s.length n) := by
  refine ((load_spec b ρ s (valid b ρ π hf s)).right _).bind ?_
  exact applyMatrix_spec b ρ π xs hf hx s le_rfl le_rfl g hg v

theorem applyForward_power (g : G) (hg : g ∈ listGroup s) (v : V) {A : ℕ}
    (h : 16 ≤ A) (hd : Fintype.card X ≤ A) (hk : xs.length ≤ A) (ha : s.length ≤ A)
    (hn : n ≤ A) :
    Uses (both π F) (applyForward xs (input b ρ s) (valid b ρ π hf s) g (b.repr v))
      (fun i => b.repr (ρ.act g v) i) (A^35) :=
  (applyForward_spec b ρ π xs hf hx s g hg v).relax (applyUnits_power h hd hk ha hn)

end GI.FiniteAlgebra.ActionProgram
