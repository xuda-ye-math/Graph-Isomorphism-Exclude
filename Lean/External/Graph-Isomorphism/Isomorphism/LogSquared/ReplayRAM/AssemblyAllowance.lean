module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyPath

@[expose] public section

/-! # Carry the first degree estimate through the local projection -/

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

def extent (v : Visit) := (v.size+2)^S.u + ((v.size+2)^S.u+2)^5

def bound (v : Visit) :=
  LogSquaredBudget (Exact.box c).param (Exact.box c).size (S.extent v) v.d

theorem extent_paid : Paid Visit.size Visit.d S.extent := by
  let n := Paid.input Visit.size Visit.d
  let z := Paid.const Visit.size Visit.d 2
  have a := (n.add z).pow S.u
  exact a.add ((a.add z).pow 5)

theorem bound_paid : Paid Visit.size Visit.d S.bound :=
  S.extent_paid.change_size _ _

variable (v : Visit) (h : S.source.Active v) (j : Mid c w e v) (hj : j ∈ S.mids v h)
include hj

theorem measured : v.d + j.val.measure ≤ S.extent v := by
  obtain ⟨r,k,_⟩ := S.compact v h j hj
  exact Nat.add_le_add (by omega : v.d ≤ (v.size+2)^S.u)
    ((j.val.compressed_size k).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by omega) 2) _))

theorem allowed (z : Row v j) : (S.phase v j z).N ≤ S.bound v := by
  let y : WholeJob := ⟨v.d,v.hd,j.val,(S.compact v h j hj).2.1⟩
  exact (y.local_le z).trans (LogSquaredBudget.mono (S.measured v h j hj) le_rfl)

end Assembly

end GI.LogSquared.Replay
end
