module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyPacket

@[expose] public section

/-! # A polynomial count for all internal and recursive questions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def path : ProgramPath S.source where
  steps v h := (S.mids v h).flatMap (S.commands v)
  trace v h := by
    rw [List.filterMap_flatMap,S.visits]
    exact List.flatMap_congr fun j _ => S.kept v j

theorem short_script (y : Phase) : (requests y).length ≤ 2 := by
  rw [requests,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (ask_cost y.r y.h y.f y.z y.good).2

variable (v : Visit) (j : Mid c w e v)

theorem row_count (hj : j.val.Compact) :
    (S.rows v j).length ≤ (v.d+2+j.val.degree)^S.family.m :=
  ((S.family.price v.d v.hd).trace j.val hj (whole j.val)
    (whole_exact _) (S.ans v j)).2.1

theorem limit (h : S.source.Active v) (hj : j ∈ S.mids v h) :
    (S.commands v j).length ≤ (v.size+2)^(S.u*S.family.m)*2 := by
  have r := S.compact v h j hj
  refine (Query.flatMap_length_le _ _ 2 (fun z _ => short_script (S.phase v j z))).trans ?_
  rw [pow_mul]
  exact Nat.mul_le_mul_right 2 ((S.row_count v j r.2.1).trans (Nat.pow_le_pow_left r.1 _))

theorem counted : S.path.Counted := by
  refine ⟨0,S.r+(S.u*S.family.m)+1,fun v h => ?_⟩
  have r := Query.flatMap_length_le _ (S.commands v) _
    (fun j hj => S.limit v j h hj)
  refine (r.trans (Nat.mul_le_mul_right _ (S.count v h))).trans ?_
  rw [LogSquaredBudget.scale,pow_zero,one_mul,pow_succ,pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Assembly

end GI.LogSquared.Replay
end
