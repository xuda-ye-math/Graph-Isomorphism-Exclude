module

public import Isomorphism.LogSquared.ReplayRAM.Source

@[expose] public section

/-! # A polynomial transcript for every valid family of children -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

open GI.RAM.Formula GI.RAM.First.Labels GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

theorem body_size (v : Visit) : (A.deck v).body.length ≤ (v.size+2)^5 :=
  (Nat.le_add_left _ 16).trans (v.j.compressed_size v.j.compact)

theorem reply_size (v : Visit) (z : Bits × Bits) (hz : z ∈ (A.deck v).log) :
    z.2.length ≤ (v.size+2)^5 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  have hs : y.val.degree < v.j.degree := (LogSquared.frame v.d).child_lt y
  exact (y.val.reply_size _ (A.correct v.d v.hd y.val)).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right hs.le 2) _)

theorem history_size (v : Visit) :
    (tape (A.deck v).log).length ≤ (v.size+2)^A.m * (2*(v.size+2)^5+1) :=
  (tape_le _ _ (A.reply_size v)).trans (Nat.mul_le_mul_right _ (A.count v))

theorem size : Paid Visit.size Visit.d (fun v => (A.deck v).space) := by
  let c := Paid.const Visit.size Visit.d
  have n := (Paid.input Visit.size Visit.d).add (c 2)
  exact space_bound (X := A.deck) ((n.pow 5).mono A.body_size)
    (((n.pow A.m).mul (((c 2).mul (n.pow 5)).add (c 1))).mono A.history_size)

theorem elapsed (E : Engine A.actual k)
    (h : Paid Visit.size Visit.d (fun v => E.fee (A.deck v))) :
    Paid Visit.size Visit.d (fun v => E.elapsed (A.deck v)) := by
  let c := Paid.const Visit.size Visit.d
  have n := (Paid.input Visit.size Visit.d).add (c 2)
  have count := (n.pow A.m).mono A.count
  have st := (c 33).mul h
  have lead := (st.add (c 18)).add h
  exact (count.add (c 1)).mul ((c 7).add (((c 1).add lead).add (st.add (c 22))))

end Source

end GI.LogSquared.Replay
end
