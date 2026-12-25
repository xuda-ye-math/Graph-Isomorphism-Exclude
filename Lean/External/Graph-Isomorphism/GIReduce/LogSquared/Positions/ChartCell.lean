module

public import GIReduce.LogSquared.Positions.ChartCases

@[expose] public section

/-!
# The union of the restricted branches is the full table entry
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
    (B J : Short A w u r)

open Coupling GI.FiniteAlgebra.Transport
variable (s : List S) (inv : D.lifted.ambient → S)
    (input : ∀ q, Candidates D η R x y z B J q)
    (f : ∀ p : Pair D.lifted.ambient, p.Reply)

def cell := Batches.assemble (sections D η B J s)
  (fun q => dispatch D η R x y z B J q inv (input q))

variable [Finite S] (hs : listGroup s = ⊤)
include hs

theorem cell_count (hu : Fintype.card X ≤ u) :
    ((cell D η R x y z B J s inv input).requests f).length ≤ 48^u := by
  refine (Batches.assemble_count _ _ f 1
    (fun q _ => dispatch_count D η R x y z B J q inv (input q) f)).trans ?_
  rw [Nat.mul_one]
  exact branch_count D η B J s hs hu

include fixedNames in
theorem cell_exact (hi : Function.LeftInverse inv η) (hc : D.lifted.LocalCommutes R)
    (hv : ∀ q ∈ sections D η B J s, Valid D η R x y E z B J q (input q)) :
    answers ((cell D η R x y z B J s inv input).run f) = grid D η R x y E z r B J := by
  apply Batches.assemble_correct _ _ f _ ((compatible D η fixedNames R x y E z r).ternary.entry B J)
  · exact fun g hg => branch_cover D η B J s hs g hg.1
  · exact fun q hq => dispatch_exact D η fixedNames R x y E z B J q inv (input q) f hi hc
      (split_branch D η fixedNames B J s hs hq) (hv q hq)

end Chart

end Mixed
end GI.LogSquared.Positions
end

