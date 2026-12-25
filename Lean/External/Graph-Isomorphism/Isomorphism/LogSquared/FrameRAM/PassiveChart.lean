module

public import Isomorphism.LogSquared.FrameRAM.PassiveView

@[expose] public section

/-! # Switch to the small-factor action without changing the comparison or the seed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.LogSquared.Positions
variable {v : Node} {r W u : ℕ}

namespace PassiveView
variable (b : PassiveView v r W)

structure Chart where
  degree : ℕ
  perm : Full b.family.T b.Z →* Perm degree
  inj : Function.Injective perm

namespace Chart
variable {b} (u : Chart b)

abbrev read := u.perm.comp b.job.incl

def node : Node where
  p := v.p
  Y := b.Z
  z := b.family.limits
  v := b.family.instanceOf b.job
  B := ⟨v.B.e,v.B.m,v.B.n,v.B.field,v.B.coeff,v.B.space⟩
  degree := u.degree
  act := u.read
  faithful := u.inj.comp b.job.injective

def model : u.node.Model := ⟨u.perm,u.inj,fun _ => rfl⟩

theorem solvable : Group.IsSolvable u.node.passiveImage := b.solvable

theorem same : u.node.solutions = v.solutions := rfl

theorem seeds : u.node.seeds = v.seeds := rfl

end Chart
end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
