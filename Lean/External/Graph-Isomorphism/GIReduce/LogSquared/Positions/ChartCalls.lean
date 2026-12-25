module

public import GIReduce.LogSquared.Positions.ChartRun

@[expose] public section

/-!
# Total number of solvable requests after the naming split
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

variable (s : List S) (reply : S → Option (GeneratorCoset (naming D η)))
    (service : LinearReplies D (namedMap D η) (named D η) (F := F) (V := V)
      (hi.comp (naming D η).subtype_injective) h main)

def total :=
  ((nameReps D η s).map fun t => calls D (namedMap D η) (named D η) R x y (η t)
    (hi.comp (naming D η).subtype_injective) h main b a service (reply t)).sum

theorem total_le (hs : listGroup s = ⊤) :
    total D η R x y hi h main b a s reply service ≤
      2^((1+rate)*(LinearLayout.mass A w+u)) := by
  have : Finite S := Finite.of_injective _ hi
  let N := LinearLayout.mass A w + u
  let f := fun t : S => calls D (namedMap D η) (named D η) R x y (η t)
    (hi.comp (naming D η).subtype_injective) h main b a service (reply t)
  have hf (t : S) : f t ≤ 2^(rate*N) :=
    calls_le D (namedMap D η) (named D η) R x y (η t)
      (hi.comp (naming D η).subtype_injective) h main b a service (reply t)
  have hb (l : List S) : (l.map f).sum ≤ l.length * 2^(rate*N) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add ih (hf t)
  have ht := (name_output D η s hs h.slots).2.1
  rw [add_mul,one_mul,pow_add]
  exact (hb _).trans (Nat.mul_le_mul_right _ (ht.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _))))

end Chart

end Mixed
end GI.LogSquared.Positions
end

