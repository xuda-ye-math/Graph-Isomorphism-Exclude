module

public import GIReduce.LogSquared.Positions.ChartRecombine
public import GIReduce.Position.Batches.Branches

@[expose] public section

/-!
# One ambient intersection suffices for a successful alignment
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

abbrev Candidates := Option (Pivot D η R x y z B J q ×
  Option (GeneratorCoset (eligible D R x B × remainder D η B)))

def Valid : Candidates D η R x y z B J q → Prop
  | none => aligners D η R x y z B J q = ∅
  | some (a,b) => ∀ g v, (g,v) ∈ answers b ↔
      ∀ t ∈ marks D r, passesMark D η R x y E z B J q a g v t

variable (inv : D.lifted.ambient → S)

def dispatch : Candidates D η R x y z B J q →
    Query (Pair.Reply (H := D.lifted.ambient)) (Option (GeneratorCoset S))
  | none => .done none
  | some (a,b) => couple D η R x y z B J q a inv b

variable (input : Candidates D η R x y z B J q)
    (f : ∀ p : Pair D.lifted.ambient, p.Reply)

theorem dispatch_count :
    ((dispatch D η R x y z B J q inv input).requests f).length ≤ 1 := by
  rcases input with _ | ⟨a,b⟩
  · exact Nat.zero_le _
  · exact couple_count D η R x y z B J q a inv b f

include fixedNames in
theorem dispatch_exact (hi : Function.LeftInverse inv η) (hc : D.lifted.LocalCommutes R)
    (hs : Split D η B J q) (hv : Valid D η R x y E z B J q input) :
    answers ((dispatch D η R x y z B J q inv input).run f) =
      q.solutions ∩ grid D η R x y E z r B J := by
  rcases input with _ | ⟨a,b⟩
  · exact (reject D η R x y E z B J q hs hv).symm
  · exact couple_exact D η fixedNames R x y E z B J q a inv b f hi hc hs
      fun g v => (hv g v).trans (recombine D η R x y E z B J q a hc g v).symm

end Chart

end Mixed
end GI.LogSquared.Positions
end

