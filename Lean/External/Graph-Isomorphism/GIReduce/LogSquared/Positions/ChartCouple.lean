module

public import GIReduce.LogSquared.Positions.ChartProduct

@[expose] public section

/-!
# Couple one independent answer back to the original group by one intersection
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

theorem factors_commute (g : eligible D R x B) (v : remainder D η B) :
    Commute ((eligible D R x B).subtype g) (remainingMap D η B v) :=
  D.lifted.batch_commute (region B.val) ⟨g.val,g.property.1.1⟩ v.val

variable (inv : D.lifted.ambient → S)
    (b : Option (GeneratorCoset (eligible D R x B × remainder D η B)))
    (f : ∀ p : Pair D.lifted.ambient, p.Reply)

def couple : Query (Pair.Reply (H := D.lifted.ambient)) (Option (GeneratorCoset S)) :=
  Coupling.join η inv q (byProduct (eligible D R x B).subtype (remainingMap D η B)
    (tailAt D η R x y z B J q a) (factors_commute D η R x B) b)

theorem couple_count :
    ((couple D η R x y z B J q a inv b).requests f).length ≤ 1 := by
  rw [couple,join_requests,List.length_map]
  exact byProduct_length _ _ _ _ _

include fixedNames in
theorem couple_exact (hi : Function.LeftInverse inv η) (hc : D.lifted.LocalCommutes R)
    (hs : Split D η B J q)
    (hb : ∀ g v, (g,v) ∈ answers b ↔ success D η R x y E z B J q a g v) :
    answers ((couple D η R x y z B J q a inv b).run f) =
      q.solutions ∩ grid D η R x y E z r B J := by
  have ht := (compatible D η fixedNames R x y E z r).ternary.entry B J
  apply join_correct _ _ _ _ _ hi _ ht
  intro t ht
  exact (byProduct_iff _ _ _ _ _ _ hb _).trans
    (product_iff D η R x y E z B J q a hc hs t ht).symm

end Chart

end Mixed
end GI.LogSquared.Positions
end

