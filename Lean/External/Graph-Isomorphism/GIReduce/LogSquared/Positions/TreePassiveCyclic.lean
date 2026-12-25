module

public import GIReduce.LogSquared.Positions.TreePassiveSeeds

@[expose] public section

/-!
# A cyclic comparison in an embedded subgroup at its actual prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {k G : Type} [Field k] [Group G]

/-- A job comes with the group embedding and a normalized problem.
The ambient group changes when passing from a grade to a full row image. -/
structure Cyclic (k G : Type) [Field k] [Group G] (d : ℕ) (α : Type) where
  H : Type
  [group : Group H]
  incl : H →* G
  injective : Function.Injective incl
  seeds : Seeds H
  F : Type
  [field : Field F]
  [finite : Finite F]
  [base : Algebra k F]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  [dim : Module.Finite F V]
  C : Type
  [ring : Ring C]
  [coeff : Algebra F C]
  [coeffDim : Module.Finite F C]
  [right : Module Cᵐᵒᵖ V]
  [tower : IsScalarTower F Cᵐᵒᵖ V]
  task : Context F H V C
  x : V
  y : V
  size : finrank k F * finrank F V = d
  restore : Stack.Reply (mixedSet task.action C x y) → α

attribute [instance] Cyclic.group Cyclic.field Cyclic.finite Cyclic.base
  Cyclic.add Cyclic.space Cyclic.dim Cyclic.ring Cyclic.coeff Cyclic.coeffDim
  Cyclic.right Cyclic.tower

variable {d : ℕ} {α : Type} (j : Cyclic k G d α)

def Cyclic.along {L : Type} [Group L] (φ : G →* L) (hi : Function.Injective φ) :
    Cyclic k L d α where
  H := j.H
  incl := φ.comp j.incl
  injective := hi.comp j.injective
  seeds := j.seeds
  F := j.F
  V := j.V
  C := j.C
  task := j.task
  x := j.x
  y := j.y
  size := j.size
  restore := j.restore

end Passive

end Mixed
end GI.LogSquared.Positions
end
