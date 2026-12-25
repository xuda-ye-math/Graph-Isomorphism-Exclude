module

public import Isomorphism.LogSquared.RelativeRAM.Series.Space

@[expose] public section

/-! # Local scripts with explicit recursive calls and conserved visit fuel -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

variable {x : Fiber}
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

def external (q : Bits × Bits) : Call := ⟨false,q.1,q.2,[q],0⟩

def child (u : Node x) : Call :=
  ⟨true,u.input,x.result (u.solve main he r hd),x.X.log (u.solve main he r hd),u.fuel⟩

def Descends (u v : Node x) : Prop :=
  v.C.depth < u.C.depth ∧ SmallCells x.s v.M ∧
    (Driver.frame v.series).length ≤ (Driver.frame u.series).length

def Allowed (u : Node x) (e : Call) : Prop :=
  (∃ q, e = external q) ∨ (∃ v, Descends u v ∧ e = child main he r hd v)

structure Valid (u : Node x) (l : List Call) : Prop where
  log : l.flatMap Call.log = x.X.log (u.solve main he r hd)
  proper : ∀ e ∈ l, Allowed main he r hd u e
  price : 1 + Stack.weight l ≤ u.fuel

structure Schedule where
  calls : Node x → List Call
  valid : ∀ u, Valid main he r hd u (calls u)

namespace Schedule
variable {main he r hd} (s : Schedule (x := x) main he r hd)

def rule : Stack.Rule := fun input script output =>
  ∃ u : Node x, input = u.input ∧ script = Stack.script (s.calls u) ∧
    output = x.result (u.solve main he r hd)

end Schedule

end GI.LogSquared.Wide.Wire.RelativeCascade
end
