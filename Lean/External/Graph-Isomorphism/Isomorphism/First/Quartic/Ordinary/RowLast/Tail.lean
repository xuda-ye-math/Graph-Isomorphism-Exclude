module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Meeting
public import Isomorphism.First.Quartic.Ordinary.RowJoined.Channel

@[expose] public section

/-!
# The continuation after the local script

Both failed tests leave a single false bit. The ordinary exit is
executed only for a successful pair, indicated by a true bit and
followed by the token read by the probe.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open RowFocus GI.Tasks

variable {t : Raised.Plan}

namespace Visit

variable (v : Visit t)

theorem tail {b : Budget} {N : ℕ} (impl : RowTrial.Gives t.rates b.k b.pass)
    (hp : b.power = Invocation.rowExitPower t) (hN : v.a.credit ≤ N)
    (z : Option v.x.Arrival) (hlen : (v.x.safe z).length ≤ b.state N) (limit : ℕ) :
    (v.finish z).answer.length ≤ b.after N ∧
    Run v.site.visible v.site.P v.site.f v.site.node b.k v.d b.tail (v.x.safe z)
      (v.finish z).answer (v.finish z).visits (v.finish z).asks limit (b.after N) := by
  cases z with
  | none =>
    have h := RowJoined.absent v.site.visible v.site.P v.site.f v.site.node b.body b.k v.d
      limit (64+96*b.allowance N)
    exact ⟨(by decide : 1 ≤ 3).trans (Nat.le_add_right _ _),
      h.weaken le_rfl (Nat.add_le_add_right (by decide : 2 ≤ 3) _)⟩
  | some q =>
    have h : (v.slot q).input.length ≤ b.state N := (Nat.le_succ _).trans hlen
    obtain ⟨hy,run⟩ := v.meeting q impl hp hN h limit
    exact ⟨hy.trans (b.coverage N).1,RowJoined.present run⟩

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last


