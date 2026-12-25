module

public import GIReduce.LogSquared.Positions.ChartMerge

@[expose] public section

/-!
# Conditional execution for each heavy naming branch, including a negative reply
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

open GI.FiniteAlgebra.Transport MulOpposite
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η)
    (h : LinearLayout A w u r p) (main : CFSG)
    {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

abbrev LinearReplies :=
  ∀ c : GeneratorCoset S, ∀ q : LinearQuestion F (pick D η fixedNames c hi h main).T
    (End F V) D.lifted.Point, q.Reply

variable (service : LinearReplies D η fixedNames (F := F) (V := V) hi h main)

def optional : Option (GeneratorCoset S) → Option (GeneratorCoset S)
  | none => none
  | some c => (recover D η fixedNames R x y z c hi h main b a).run (service c)

theorem optional_exact [Finite F] (hd : D.lifted.LocalCommutes R)
    {q : Option (GeneratorCoset S)}
    (hq : answers q = Matches (permute D η r) (grid D η R x y E z r)) :
    answers (optional D η fixedNames R x y z hi h main b a service q) =
      goal D η R x y z := by
  cases q with
  | none =>
    have hs := survives D η R x y E z r
    rw [← hq] at hs
    exact (Set.eq_empty_of_subset_empty hs).symm
  | some c => exact exact_branch D η fixedNames R x y E z c hi h main b a (service c) hd hq

def calls : Option (GeneratorCoset S) → ℕ
  | none => 0
  | some c => ((recover D η fixedNames R x y z c hi h main b a).requests (service c)).length

theorem calls_le (q : Option (GeneratorCoset S)) :
    calls D η fixedNames R x y z hi h main b a service q ≤
      2^(rate*(LinearLayout.mass A w+u)) := by
  cases q with
  | none => exact Nat.zero_le _
  | some c => exact (request_bounds D η fixedNames R x y z c hi h main b a (service c)).1

end Chart

end Mixed
end GI.LogSquared.Positions
end

