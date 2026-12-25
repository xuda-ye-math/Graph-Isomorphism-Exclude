module

public import GIReduce.Algebra.Finite.Cost.Transition.Refresh

@[expose] public section

/-!
# Preparing one child inside a coset

The output consists of the new generator matrices and the target
pulled back by the representative. The generators are stored as
elements of the old cover. Their subgroup membership follows
from the unchanged generator roster.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Transition

open ActionProgram Module Duplex
open ActionProgram.Arithmetic (Square)

variable {G X F : Type*} [Group G] [Fintype X] [Field F] [DecidableEq F] {n : ℕ}

def childRows (xs : List X) (ps : List (G × Square F n)) (v : Valid (Fintype.card X) ps)
    (s : List G) (z : G) (ts : List (Fin n → F)) :
    Query (Refined G X F) (List (G × Square F n) × List (Fin n → F)) :=
  (refresh xs ps v s).bind fun ys =>
    (pullRows xs ps v z ts).bind fun us => .done (ys,us)

def childAffine (xs : List X) (ps : List (G × Square F (n+1)))
    (v : Valid (Fintype.card X) ps) (s : List G) (z : G) (t : Fin n → F) :
    Query (Refined G X F) (List (G × Square F (n+1)) × (Fin n → F)) :=
  (refresh xs ps v s).bind fun ys =>
    (pullAffine xs ps v z t).bind fun u => .done (ys,u)

def child (b g : ℕ) := g*scale b g ^ 35 + shift b g

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {c : Capacity P} {N : Frame.{u,v} p P} {h : ℕ} (e : Fits c N h)
    (b : Basis (Fin N.dimension) (ZMod p) N.V)
    (s : List N.G) (hs : s.length ≤ c.g) (z : N.G)

include e hs

theorem childRows_spec (x : Rows N) (a : SmallRows c x) :
    Uses (both N.π (ZMod p))
      (childRows N.points (input b N.action N.gens) (valid b N.action N.π N.faithful N.gens)
        s z (cols b x.ts))
      (input b N.action s,cols b (x.restrict s z).ts) (child c.b c.g) := by
  have hr := refresh_spec b N.action N.π N.points N.faithful N.full N.gens N.generated s
  refine (hr.relax (Nat.mul_le_mul hs (limit e (Nat.le_succ _)))).bind ?_
  exact (rows_spec e b x a s z).thenRet (Prod.mk _)

theorem childAffine_spec (x : Affine N) :
    Uses (both N.π (ZMod p))
      (childAffine N.points (affineInput b N.action x.f N.gens)
        (validAffine b N.action x.f x.cocycle N.π N.faithful N.gens)
        s z (b.repr x.target))
      (affineInput b N.action x.f s,fun i => b.repr (x.restrict s z).target i) (child c.b c.g) := by
  have hr := refresh_affine b N.action N.π N.points N.faithful N.full N.gens N.generated
    x.f x.cocycle s
  refine (hr.relax (Nat.mul_le_mul hs (limit e le_rfl))).bind ?_
  exact (affine_spec e b x s z).thenRet (Prod.mk _)

end GI.FiniteAlgebra.Dispatch.Cost.Transition
