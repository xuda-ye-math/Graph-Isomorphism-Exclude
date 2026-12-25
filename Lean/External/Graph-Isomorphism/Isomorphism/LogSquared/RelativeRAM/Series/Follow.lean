module

public import Isomorphism.LogSquared.RelativeRAM.Series.Ledger

@[expose] public section

/-! # Every internal call consumes precisely the first remaining factor -/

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

namespace Section
variable {x : Fiber} (v : Section x)

abbrev p := v.K.orbits v.ρ

def cost (m : ℕ) :=
  Tables.Fixed.charge (allowance x) m v.tail.depth (coefficient v.tail.sizes)

variable {m : ℕ} (σ : RightAction x.H (Fin m)) (h : v.U ≤ σ.toPerm.ker)
    (Y : Cells x.H m) (pos : 1 ≤ m) (bound : m ≤ allowance x ^ 4)

def follow (ok : x.Legal σ Y) : Node x :=
  ⟨v.U,v.tail,v.narrow.2,(max_le_iff.mp v.cut).2,m,pos,bound,σ,h,Y,v.fixed.trans v.K.chief.strict.le,ok⟩

theorem shorter (ok : x.Legal σ Y) (small : SmallCells x.s Y) :
    Descends v.node (v.follow σ h Y pos bound ok) := by
  refine ⟨Nat.lt_succ_self _,small,?_⟩
  change (Driver.frame v.remainder).length ≤ (Driver.frame v.node.series).length
  rw [v.series,Driver.frame_word,Driver.frame_word,List.length_append,List.length_append,
    Codec.nat_length,Codec.nat_length,List.length_append,List.length_append]
  omega

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

abbrev next : Series.Solver x.X.F x.X.c x.X.w x.X.u v.U := VisibleTable.walk x.D x.h x.fee x.hi main he r hd x.hk v.tail (v.fixed.trans v.K.chief.strict.le) v.narrow.2
abbrev visit := VisibleTable.visit x.D x.h x.fee v.ρ x.hi main he r hd x.hk v.K v.fixed v.narrow.1
  (v.next main he r hd) v.kernel v.M
abbrev align := VisibleTable.align x.D x.fee (σ := v.p.action) (v.visit main he r hd)
abbrev grid := Series.matrix (v.align main he r hd)

end Section

end GI.LogSquared.Wide.Wire.RelativeCascade
end
