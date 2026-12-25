module

public import Isomorphism.LogSquared.RelativeRAM.Table.Atlas

@[expose] public section

/-! # Suffix order of the actual scope intersections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Fiber

variable (x : Fiber) (c : List x.Value)

abbrev suffix (k : ℕ) := x.conjunction (c.drop (c.length-k))
abbrev index (j : Fin c.length) : Fin c.length := ⟨c.length-(j.val+1),by omega⟩
abbrev operand (j : Fin c.length) := c.get (x.index c j)

abbrev turn (j : Fin c.length) :=
  x.meet (x.operand c j) ((x.suffix c j.val).run x.X.f)

theorem suffix_zero :
    x.suffix c 0 = .charge x.fee
      (.done (Orbit.start x.D.base)) := by
  rw [suffix,Nat.sub_zero,List.drop_length]
  rfl

theorem suffix_full : x.suffix c c.length = x.conjunction c := by
  rw [suffix,Nat.sub_self,List.drop_zero]

theorem suffix_step (j : Fin c.length) :
    x.suffix c (j.val+1) = (x.suffix c j.val).bind (x.meet (x.operand c j)) := by
  have len : c.length-(j.val+1) < c.length := by omega
  rw [suffix,List.drop_eq_getElem_cons len,conjunction,VisibleTable.impose]
  rw [show c.length-(j.val+1)+1 = c.length-j.val by omega]
  rfl

theorem suffix_value (j : Fin c.length) :
    x.result (x.turn c j) = x.result (x.suffix c (j.val+1)) := by
  rw [result,result,Sweep.Port.output,Sweep.Port.output,x.suffix_step,Query.run_bind]

theorem suffix_requests (k : ℕ) (hk : k ≤ c.length) :
    (x.suffix c k).requests x.X.f = ((List.finRange c.length).take k).flatMap
      (fun j => (x.turn c j).requests x.X.f) := by
  induction k with
  | zero => rw [x.suffix_zero,List.take_zero]; rfl
  | succ k ih =>
    let j : Fin c.length := ⟨k,hk⟩
    have lt : k < (List.finRange c.length).length := by simpa using hk
    rw [x.suffix_step c j, Query.requests_bind, List.take_succ_eq_append_getElem lt,
      List.flatMap_append,List.flatMap_singleton,ih (by omega),List.getElem_finRange]
    rfl

theorem conjunction_requests :
    (x.conjunction c).requests x.X.f = (List.finRange c.length).flatMap
      (fun j => (x.turn c j).requests x.X.f) := by
  have h := x.suffix_requests c c.length le_rfl
  rw [x.suffix_full,List.take_of_length_le (by simp)] at h
  exact h

end Fiber

end GI.LogSquared.Wide.Wire.RelativeRun
end
