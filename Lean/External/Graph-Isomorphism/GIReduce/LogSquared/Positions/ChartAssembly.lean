module

public import GIReduce.LogSquared.Positions.ChartSolve

@[expose] public section

/-!
# Generator bound and aggregate cost in subset intersection requests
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

theorem compact :
    GI.Position.BudgetTest.Short (assemble D η R x y hi h main b a s hs c f service) := by
  have : Finite S := Finite.of_injective _ hi
  let L := domain D η hi
  intro v hv
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact (compressWith_order (GI.Sift.fastMember_correct L.ρ L.faithful L.points L.covers)
    d.generators).trans (Subgroup.card_le_card_group _)

def comparisons : ℕ :=
  let _ : Finite S := Finite.of_injective _ hi
  let l := initial D η s hs h.slots
  let T := outer D (namedMap D η) l (initial_generated D η s hs h.slots) r
  ((nameReps D η s).map fun t => ((T.run (c t)).requests f).length).sum

omit [DecidableEq S] in
theorem comparisons_le :
    comparisons D η hi h s hs c f ≤ 2^(LinearLayout.mass A w + (20*u+7)) := by
  have : Finite S := Finite.of_injective _ hi
  let l := initial D η s hs h.slots
  let T := outer D (namedMap D η) l (initial_generated D η s hs h.slots) r
  let g := fun t : S => ((T.run (c t)).requests f).length
  have hg (t : S) : g t ≤ 2^(20*u+7) :=
    outer_count D (namedMap D η) l (initial_generated D η s hs h.slots) (c t) f h.slots
  have hb (v : List S) : (v.map g).sum ≤ v.length * 2^(20*u+7) := by
    induction v with
    | nil => simp
    | cons t v ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add ih (hg t)
  rw [pow_add]
  exact (hb _).trans (Nat.mul_le_mul_right _ (name_output D η s hs h.slots).2.1)

end Chart

end Mixed
end GI.LogSquared.Positions
end

