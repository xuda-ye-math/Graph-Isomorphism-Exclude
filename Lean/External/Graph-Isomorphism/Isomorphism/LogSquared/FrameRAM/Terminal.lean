module

public import Isomorphism.LogSquared.FrameRAM.Tested
public import GIReduce.LogSquared.Positions.TreePassiveTerminalInput

@[expose] public section

/-! # Pay for the active image and solve on the actual passive kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

abbrev residual (v : Node) := terminalGroup (label v.v.q.incl)

theorem residual_solvable (v : Node)
    (hs : Group.IsSolvable (perm v.v.q.incl).toPerm.range) :
    Group.IsSolvable v.residual := by
  let _ : Group.IsSolvable v.v.envelope.image := hs
  exact v.v.terminal_solvable v.v.envelope v.v.start 1

theorem Data.terminal (h : Data Γ a)
    (hs : ∀ i, Group.IsSolvable (perm (a i).v.q.incl).toPerm.range)
    (t : Tests Γ a (fun i => (a i).residual))
    (small : ∀ i, (a i).v.active ≤ (a i).z.M)
    {cap : α → ℕ} (hc : Num Γ cap) (reserve : ∀ i, 2^(a i).z.M ≤ cap i) :
    Solved Γ a :=
  h.tested _ (fun i => (a i).residual_solvable (hs i)) t hc
    (fun i => ((a i).v.enumeration (small i)).2.trans (reserve i))

end Node

end GI.LogSquared.FrameRAM
end
