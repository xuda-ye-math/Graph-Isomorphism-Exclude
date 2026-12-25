module

public import Isomorphism.LogSquared.RelativeRAM.Table.ChiefPulled

@[expose] public section

/-! # Recursive table requests with a suffix of the lifted chief series -/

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

def allowance (x : Fiber) := x.X.N ^ massPower

theorem capacity (x : Fiber) : x.X.N ≤ allowance x :=
  Nat.le_self_pow (by unfold massPower; omega) _

theorem minimum (x : Fiber) : 16 ≤ allowance x := x.env.min.trans (capacity x)

structure Node (x : Fiber) where
  B : Subgroup x.H
  C : Chain x.H x.s B
  narrow : C.narrow x.X.N
  product : C.sizes.prod ≤ allowance x ^ 4
  n : ℕ
  pos : 1 ≤ n
  rows : n ≤ allowance x ^ 4
  ρ : RightAction x.H (Fin n)
  kernel : B ≤ ρ.toPerm.ker
  M : Cells x.H n
  fixed : (x.μ.comp x.D.embed).ker ≤ B
  legal : x.Legal ρ M

namespace Node
variable {x : Fiber} (u : Node x)

abbrev series := TablesRun.Refinement.tape x.D.base.action u.C
abbrev table := packet x.D.base u.ρ u.M
def input := Driver.frame u.series ++ u.table.encode
def fuel := Tables.Fixed.charge (allowance x) u.n u.C.depth (coefficient u.C.sizes)

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

abbrev solve := VisibleTable.walk x.D x.h x.fee x.hi main he r hd x.hk u.C u.fixed u.narrow u.ρ u.kernel u.M

theorem short : Compact x.s (x.X.output (u.solve main he r hd)) :=
  (VisibleTable.walk_trace x.D x.h x.fee x.X.f u.ρ x.hi main he r hd x.hk u.C u.fixed u.narrow
    (capacity x) u.product x.env u.kernel u.M u.pos u.rows).2.2.1

end Node

end GI.LogSquared.Wide.Wire.RelativeCascade
end
