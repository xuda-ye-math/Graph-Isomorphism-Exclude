module

public import GIReduce.LogSquared.Positions.SpanFixed

@[expose] public section

/-!
# Explicit product coordinates for the heavy span subgroup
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


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq

abbrev LocalTuple := ∀ i : Heavy A w u, D.lifted.locals (A.color i.val)

def tupleAt (g : heavyCore D) : LocalTuple D :=
  fun i => ⟨g.val.val.base i.val,D.lifted.local_mem g.val i.val⟩

def baseAt (a : LocalTuple D) (i : X) : D.Base :=
  if hi : Nat.clog 2 (u+2) ≤ w (A.color i) then (a ⟨i,hi⟩).val else 1

def coreOf (a : LocalTuple D) : heavyCore D := by
  let g : Wreath D.Base X := ⟨baseAt D a,1⟩
  have hg : g ∈ D.lifted.ambient := by
    apply (D.lifted.ambient_iff _).mpr
    refine ⟨fun _ => rfl,?_,fun i h => D.lifted.letter_sign 1 i h⟩
    intro i
    change baseAt D a i ∈ D.lifted.locals (A.color i)
    unfold baseAt
    split
    next hi => exact (a ⟨i,hi⟩).property
    next => exact Subgroup.one_mem _
  refine ⟨⟨g,hg⟩,(core_iff D _).mpr ⟨fun _ => rfl,?_⟩⟩
  intro i
  exact dite_eq_right (not_le.mpr i.property)

theorem tuple_core (a : LocalTuple D) : tupleAt D (coreOf D a) = a := by
  funext i
  apply Subtype.ext
  change baseAt D a i.val = (a i).val
  rw [baseAt,dite_eq_left i.property]

def coreProduct : heavyCore D ≃* LocalTuple D where
  toFun := tupleAt D
  invFun := coreOf D
  left_inv g := core_unique D fun i =>
    congrArg Subtype.val (congrFun (tuple_core D (tupleAt D g)) i)
  right_inv := tuple_core D
  map_mul' g k := by
    funext i
    apply Subtype.ext
    change (g.val.val*k.val.val).base i.val = g.val.val.base i.val*k.val.val.base i.val
    have ho : g.val.val.outer = 1 := Equiv.Perm.ext ((core_iff D _).mp g.property).1
    rw [Wreath.mul_base,ho]
    rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

