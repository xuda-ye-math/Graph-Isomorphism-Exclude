module

public import GIReduce.Algebra.Finite.Cost.Action.Homogeneous

@[expose] public section

/-!
# Evaluating an affine action from linear and translation generators
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex Module
open Arithmetic (Square)

variable {F G V X : Type*} [Field F] [DecidableEq F] [Group G] [DecidableEq G]
    [AddCommGroup V] [Module F V] {n : ℕ} [Fintype X] [DecidableEq X]
    (b : Basis (Fin n) F V) (ρ : LinearRight F G V)
    (f : G → V) (hc : ρ.Cocycle f) (π : RightAction G X)
    (xs : List X) (hf : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs) (s : List G)

def applyAffine (xs : List X) (ps : List (G × Square F (n+1)))
    (h : Valid (Fintype.card X) ps) (g : G) (v : Fin n → F) :
    Query (Refined G X F) (Fin n → F) :=
  (applyForward xs ps h g (column 1 v)).bind fun z => .done (fun i => z i.succ)

include hf hc

omit [DecidableEq G] [DecidableEq X] [DecidableEq F] in
theorem validAffine : Valid (Fintype.card X) (affineInput b ρ f s) := by
  rw [affineInput_eq b ρ f hc]
  exact valid _ _ π hf _

include hx

theorem applyAffine_spec (g : G) (hg : g ∈ listGroup s) (v : V) :
    Uses (both π F)
      (applyAffine xs (affineInput b ρ f s) (validAffine b ρ f hc π hf s) g (b.repr v))
      (fun i => b.repr (ρ.act g v + f g) i)
      (applyUnits (Fintype.card X) xs.length s.length (n+1)) := by
  suffices ∀ ps, ps = input (augmented b) (ρ.homogenize f hc) s → ∀ h,
      Uses (both π F) (applyAffine xs ps h g (b.repr v))
        (fun i => b.repr (ρ.act g v + f g) i)
        (applyUnits (Fintype.card X) xs.length s.length (n+1)) from
    this _ (affineInput_eq b ρ f hc s) _
  rintro _ rfl h
  unfold applyAffine
  rw [oneColumn]
  refine (applyForward_spec (augmented b) _ π xs hf hx s g hg (v,1)).bind (b := 0) ?_
  exact (Uses.ret _ _ _).replace (funext (extractColumn b ρ f hc g v))

theorem displacement_power (g : G) (hg : g ∈ listGroup s) {A : ℕ} (h : 16 ≤ A)
    (hd : Fintype.card X ≤ A) (hk : xs.length ≤ A) (ha : s.length ≤ A) (hn : n+1 ≤ A) :
    Uses (both π F)
      (applyAffine xs (affineInput b ρ f s) (validAffine b ρ f hc π hf s) g (fun _ => 0))
      (fun i => b.repr (f g) i) (A^35) := by
  have hu := applyAffine_spec b ρ f hc π xs hf hx s g hg 0
  simp only [map_zero,zero_add] at hu
  exact hu.relax (applyUnits_power h hd hk ha hn)

end GI.FiniteAlgebra.ActionProgram
