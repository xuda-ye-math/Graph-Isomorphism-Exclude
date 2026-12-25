module

public import Isomorphism.LogSquared.RelativeRAM.Series.Section

@[expose] public section

/-! # One nonterminal routine suffices for the whole stack -/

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

structure Turns where
  calls : Section x → List Call
  valid : ∀ v, Valid main he r hd v.node (calls v)

namespace Node
variable (u : Node x)

theorem last (h : u.series = []) :
    u.solve main he r hd = VisibleTable.terminal x.D x.h x.fee x.hi u.M := by
  cases u with
  | mk B C narrow product n pos rows ρ kernel M fixed legal =>
    cases C with
    | top => rfl
    | step K tail =>
      let v : Section x := ⟨_,_,K,tail,narrow,product,n,pos,rows,ρ,kernel,M,fixed,legal⟩
      exact (v.nonempty h).elim

theorem solo : Valid main he r hd u (outside (x.X.log (u.solve main he r hd))) := by
  refine ⟨outside_log _,?_,?_⟩
  · intro e mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact Or.inl ⟨q,rfl⟩
  rw [outside_weight,Nat.add_zero]
  have hn := u.pos
  have hc := coefficient_positive u.C.sizes
  have hw : 0 < allowance x := lt_of_lt_of_le (by decide : 0 < 16) (minimum x)
  unfold fuel Tables.Fixed.charge
  exact Nat.mul_pos (Nat.pow_pos hn) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hc)
    (Nat.pow_pos hw))

end Node

namespace Turns
variable {main he r hd} (t : Turns (x := x) main he r hd)

def schedule : Schedule (x := x) main he r hd where
  calls u := if h : u.series = [] then outside (x.X.log (u.solve main he r hd))
    else t.calls (u.head h)
  valid u := by
    split
    · exact u.solo main he r hd
    · rename_i h
      have ok := t.valid (u.head h)
      rw [u.head_node] at ok
      exact ok

end Turns

end GI.LogSquared.Wide.Wire.RelativeCascade
end
