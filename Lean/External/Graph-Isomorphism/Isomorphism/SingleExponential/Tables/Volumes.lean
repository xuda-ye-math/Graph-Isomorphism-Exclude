module

public import Isomorphism.SingleExponential.Tables.Dialogue
public import Isomorphism.First.Caller.Primitive.Growth

@[expose] public section

/-!
# Charging the replay to the input and actual calls

Each entry in the log contributes one turn and one reply frame.
Summing first over the ordered list of calls includes duplicates.
The startup charge is part of the reduction even for the empty trace.
-/

noncomputable section

namespace GI.SingleExponential.Table.Execution

open GI.RAM GI.Tables GI.Graph.FirstPlans.Frame
open GI.Quartic.OrdinaryRAM (tape)
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.Layers

variable (x : Execution) (main : GI.CFSG.Factors)

def budget := x.input.length + 2 + x.d + (x.task main).localCost x.f +
  ((x.path main).map x.size).sum

def fee (q : x.Request) := 2*(x.reply q).length + 2

theorem recorded (qs : List x.Request) :
    (qs.map x.label).length + (tape (qs.map x.label)).length = (qs.map x.fee).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,tape,List.flatMap_cons,
      List.length_append,Driver.frame_length,fee,label] at ih ⊢
    omega

theorem reply_cost (q : x.Request) : x.fee q ≤ 4 * x.size q ^ 7 := by
  have pos : 0 < x.size q := q.val.problem.volume_pos (addAuxiliary x.R q.val.extra)
  have hp : 1 ≤ x.size q ^ 7 := Nat.one_le_pow _ _ pos
  have hs : (x.reply q).length ≤ x.size q ^ 7 :=
    GI.Graph.FirstPlans.Frame.Layers.Primitive.response_length
      (addAuxiliary x.R q.val.extra) q.val.problem (x.f q) (x.good q)
  unfold fee
  omega

theorem asks (qs : List x.Request) :
    (qs.map x.label).length + (tape (qs.map x.label)).length ≤ 4 * (qs.map x.size).sum ^ 7 :=
  (x.recorded qs).le.trans (Resolve.sum_cost x.fee x.size 4 7 (by decide) x.reply_cost qs)

theorem price :
    (x.source main).totalAt TableScale.request ≤ 5 * (x.budget main) ^ 7 := by
  have init : TableScale.request.value x.d ≤ (x.task main).localCost x.f :=
    Nat.le_add_right _ _
  have hc := x.asks (x.path main)
  have hv : ((x.path main).map x.size).sum ≤ x.budget main := Nat.le_add_left _ _
  have hv' := Nat.pow_le_pow_left hv 7
  have hm := Nat.le_self_pow (by decide : 7 ≠ 0) (x.budget main)
  change 2 + x.d + TableScale.request.value x.d + x.input.length +
    ((x.path main).map x.label).length + (tape ((x.path main).map x.label)).length ≤ _
  unfold budget at *
  omega

theorem charge (r : Routine) :
    r.fee ((x.source main).totalAt TableScale.request) ≤
      (r.A * 5 ^ r.b) * (x.budget main) ^ (7 * r.b) := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.price main) r.b)).trans
  rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]

end GI.SingleExponential.Table.Execution
