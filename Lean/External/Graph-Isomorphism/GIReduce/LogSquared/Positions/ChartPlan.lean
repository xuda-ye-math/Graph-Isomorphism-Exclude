module

public import GIReduce.LogSquared.Positions.ChartFix

@[expose] public section

/-!
# A list of solvable linear questions for the nonempty branch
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
variable [Fintype ι] (c : GeneratorCoset S)


variable [DecidableEq S] (hi : Function.Injective η) (h : LinearLayout A w u r p)
    (main : CFSG) {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

abbrev subDomain := domain D (inside D η c) (hi.comp (branch c).subtype_injective)

def pick := chooseSolvable D (inside D η c) (still D η fixedNames c)
  (hi.comp (branch c).subtype_injective) (internal c.generators)
  (internal_generated c.generators) h main

def joinList (r : ℕ) := base D (inside D η c) (still D η fixedNames c)
  (hi.comp (branch c).subtype_injective) (internal c.generators)
  (internal_generated c.generators) r

theorem joinList_eq (r : ℕ) :
    listGroup (joinList D η fixedNames c hi r) =
      core D (inside D η c) (still D η fixedNames c) r :=
  (computed D (inside D η c) (still D η fixedNames c) (hi.comp (branch c).subtype_injective)
    (internal c.generators) (internal_generated c.generators) r).1

def recover : Query (LinearQuestion.Reply (F := F) (H := (pick D η fixedNames c hi h main).T)
    (V := End F V) (P := D.lifted.Point)) (Option (GeneratorCoset S)) :=
  let L := subDomain D η c hi
  (pick D η fixedNames c hi h main).plan L.ρ L.points L.faithful L.covers
    (R.action.comap η) b (cyclicRows a x) (cyclicRows a ((R.move z 1).symm y))
    (branch c).subtype c.rep (internal c.generators) (joinList D η fixedNames c hi r)

end Chart

end Mixed
end GI.LogSquared.Positions
end

