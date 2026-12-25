module

public import GIReduce.LogSquared.Positions.ChartSubset

@[expose] public section

/-!
# Obtain every relaxed reply from the saved batch cells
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

variable (s : List S) (hs : listGroup s = ⊤)
    (c : S → Tables.Subset.Cells (naming D η) (Short A w u r))
    (f : ∀ q : Coupling.Pair (naming D η), q.Reply)
    (service : LinearReplies D (namedMap D η) (named D η) (F := F) (V := V)
      (hi.comp (naming D η).subtype_injective) h main)

def solve (t : S) :=
  let _ : Finite S := Finite.of_injective _ hi
  let l := initial D η s hs h.slots
  let T := outer D (namedMap D η) l (initial_generated D η s hs h.slots) r
  (T.run (c t)).run f

def Saved : Prop :=
  ∀ t ∈ nameReps D η s, Tables.Subset.meaning (c t) =
    grid D (namedMap D η) R x y E (η t) r

omit [DecidableEq S] in
theorem solve_good (hc : Saved D η R x y E s c) :
    Good D η R x y E s (solve D η hi h s hs c f) r := by
  have : Finite S := Finite.of_injective _ hi
  intro t ht
  exact outer_exact D (namedMap D η) (named D η) R x y E (η t) (initial D η s hs h.slots)
    (initial_generated D η s hs h.slots) (c t) f (hc t ht)

def assemble :=
  run D η R x y hi h main b a s (solve D η hi h s hs c f) service

theorem assemble_exact [Finite F] (hd : D.lifted.LocalCommutes R)
    (hc : Saved D η R x y E s c) :
    answers (assemble D η R x y hi h main b a s hs c f service) =
      mixedSet (R.action.comap η) C x y :=
  run_exact D η R x y E hi h main b a s _ service hd hs
    (solve_good D η R x y E hi h s hs c f hc)

end Chart

end Mixed
end GI.LogSquared.Positions
end

