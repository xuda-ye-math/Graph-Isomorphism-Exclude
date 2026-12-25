module

public import GIReduce.LogSquared.Positions.ChartCell
public import GIReduce.LogSquared.Positions.ChartSolve

@[expose] public section

/-!
# Filling the saved cells using the computed inverse on the named subgroup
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

variable (x y : V) (E : Choices D R x)
open Coupling GI.FiniteAlgebra.Transport
attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] (hi : Function.Injective η)
    (h : LinearLayout A w u r p) (s : List S) (hs : listGroup s = ⊤)

abbrev Pieces (r : ℕ) := ∀ t : S, ∀ B J : Short A w u r, ∀ q,
  Candidates D (namedMap D η) R x y (η t) B J q

variable (pieces : Pieces D η R x y r) (f : ∀ q : Pair D.lifted.ambient, q.Reply)

def undo :=
  let _ : Finite S := Finite.of_injective _ hi
  Coupling.recover (namedMap D η) D.lifted.mixedAction (domain D η hi).points
    (initial D η s hs h.slots)

theorem undo_left : Function.LeftInverse (undo D η hi h s hs) (namedMap D η) := by
  let _ : Finite S := Finite.of_injective _ hi
  exact Coupling.recover_left _ _ _ _ (hi.comp (naming D η).subtype_injective)
    D.lifted.mixed_faithful (domain D η hi).covers (initial_generated D η s hs h.slots)

def fill (t : S) : Tables.Subset.Cells (naming D η) (Short A w u r) :=
  let _ : Finite S := Finite.of_injective _ hi
  fun B J => (cell D (namedMap D η) R x y (η t) B J (initial D η s hs h.slots)
    (undo D η hi h s hs) (pieces t B J)).run f

def Prepared : Prop :=
  let _ : Finite S := Finite.of_injective _ hi
  ∀ t ∈ nameReps D η s, ∀ B J,
    ∀ q ∈ sections D (namedMap D η) B J (initial D η s hs h.slots),
      Valid D (namedMap D η) R x y E (η t) B J q (pieces t B J q)

theorem fill_exact (hc : D.lifted.LocalCommutes R)
    (hp : Prepared D η R x y E hi h s hs pieces) :
    Saved D η R x y E s (fill D η R x y hi h s hs pieces f) := by
  let _ : Finite S := Finite.of_injective _ hi
  intro t ht
  funext B J
  exact cell_exact D (namedMap D η) (named D η) R x y E (η t) B J
    (initial D η s hs h.slots) (undo D η hi h s hs) (pieces t B J) f
    (initial_generated D η s hs h.slots) (undo_left D η hi h s hs) hc (hp t ht B J)

end Chart

end Mixed
end GI.LogSquared.Positions
end

