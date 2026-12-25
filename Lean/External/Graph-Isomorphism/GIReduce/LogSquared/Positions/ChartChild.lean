module

public import GIReduce.LogSquared.Positions.ChartResult
public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# A marked coset needs one mixed comparison on the projected complement
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)

open Coupling GI.FiniteAlgebra.Transport
variable (a : Pivot D η R x y z B J q)

variable (hc : D.lifted.LocalCommutes R) (t : (globalHeavy D).Frame × Option (Heavy A w u))

abbrev coefficient := (E B.val).testAlgebra (marked D R x B t)

def compareAt (l : eligible D R x B) : Set (remainder D η B) :=
  let A := (E B.val).child (Y := side D B) (x := source D R x B.val) rfl
    (commute D R hc B.val) (marked D R x B t)
  mixedSet (A.action.comap (outside D η B)) (coefficient D R x E B t)
    (((E B.val).lift l).val.unop (source D R x B.val)) (destination D η R x y z B J q a)

theorem compare_iff (g l : eligible D R x B) (v : remainder D η B)
    (hl : l⁻¹ * g ∈ marked D R x B t) :
    passesMark D η R x y E z B J q a g v t ↔ v ∈ compareAt D η R x y E z B J q a hc t l := by
  refine ((E B.val).passes_coset (source D R x B.val)
    (destination D η R x y z B J q a) v.val.val hl).trans ?_
  exact (E B.val).passes_iff (x := source D R x B.val) rfl (commute D R hc B.val)
    (marked D R x B t) (destination D η R x y z B J q a) l v.val

end Chart

end Mixed
end GI.LogSquared.Positions
end

