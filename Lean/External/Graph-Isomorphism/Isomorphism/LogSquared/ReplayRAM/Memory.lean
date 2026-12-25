module

public import Isomorphism.LogSquared.ReplayRAM.Routing

@[expose] public section

/-! # Bound the full history from local charges and compressed recursive replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Routing

variable {A : Source} {k : ℕ} {R : Routing A} (D : R.Local k)

namespace Local

def bound (v : Visit) := (v.size+2)^5 + (scale v.d + D.length v + D.time v)

theorem bound_paid : Paid Visit.size Visit.d D.bound := by
  have n := (Paid.input Visit.size Visit.d).add (Paid.const _ _ 2)
  exact (n.pow 5).add (((Paid.scale _ _).add D.sized).add D.paid)

theorem size (v : Visit) {z : Bits × Bits} (h : z ∈ (R.trace v).full.log) :
    z.2.length ≤ D.bound v := by
  obtain ⟨⟨b,q,r⟩,inPath,rfl⟩ := List.mem_map.mp h
  change r.length ≤ _
  cases b with
  | false => exact (R.fits v q r inPath).trans (Nat.le_add_right _ _)
  | true =>
    have hr := (D.run v q r inPath).length
    rw [header,List.length_append,Codec.nat_length] at hr
    have hd : (R.trace v).d + 1 ≤ scale v.d :=
      (Nat.le_succ _).trans (Scales.mk v.d).degree_le_P
    exact hr.trans ((Nat.add_le_add_right (Nat.add_le_add hd (D.limit v q r inPath)) _).trans
      (Nat.le_add_left _ _))

def Counted (R : Routing A) : Prop :=
  Paid Visit.size Visit.d (fun v => (R.path v).length)

include D in
theorem space (hc : Counted R) : Paid Visit.size Visit.d (fun v => (R.trace v).full.space) := by
  let c := Paid.const Visit.size Visit.d
  have n := (Paid.input Visit.size Visit.d).add (c 2)
  have log := hc.mul (((c 2).mul D.bound_paid).add (c 1))
  refine space_bound (X := fun v => (R.trace v).full) ((n.pow 5).mono A.body_size) ?_
  refine log.mono fun v => (tape_le _ (D.bound v) (fun z => D.size v)).trans ?_
  change ((R.path v).map Event.code).length * _ ≤ _
  rw [List.length_map]

end Local
end Routing

end GI.LogSquared.Replay
end
