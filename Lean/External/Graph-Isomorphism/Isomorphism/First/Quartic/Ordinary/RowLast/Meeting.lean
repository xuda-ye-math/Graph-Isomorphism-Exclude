module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Events
public import Isomorphism.First.Quartic.Ordinary.RowLast.Budget
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Price

@[expose] public section

/-!
# Calling the ordinary exit on a successful meeting

The token produced by the short script is enough to issue the exit
request and to decode its reply. Neither program receives the semantic
witness of the arrival. We bound the exit by the same exponent as in
the ordinary restoration dialogue.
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
variable (q : v.x.Arrival) {b : Budget} {N : ℕ}

theorem degree :
    (v.call q).p.param + (v.call q).p.size ≤ Invocation.rowDegree t :=
  le_max_right _ _

theorem prepared (hp : b.power = Invocation.rowExitPower t) (hN : v.a.credit ≤ N) :
    (v.call q).Prepared b.exit b.k N := by
  unfold Budget.exit
  rw [hp]
  exact v.a.rowExit_prepared v.y hN (v.call q) (v.degree q) b.traversal b.k

theorem answer_size (hp : b.power = Invocation.rowExitPower t) (hN : v.a.credit ≤ N) :
    ((v.call q).word.reply ((v.call q).branch.body.run v.site.f)).length ≤ b.response N := by
  unfold Budget.response
  rw [hp]
  exact v.a.rowResponse v.y hN b.short b.short b.exit b.k (v.call q) (v.degree q)

private theorem run_meeting {a : Site} (x : Call a) (input output : Bits)
    (cap : Capacity a.d N) (prep : x.Prepared b.exit b.k N)
    (rep : (x.word.reply (x.branch.body.run a.f)).length ≤ b.response N)
    (hint : input.length ≤ b.state N)
    (probe : b.pass.probe.Runs b.k a.d input (true :: x.word.input))
    (pull : b.pass.pull.Runs b.k a.d (record (x.word.reply (x.branch.body.run a.f)) input) output)
    (limit : ℕ) :
    output.length ≤ b.allowance N ∧
    Run a.visible a.P a.f a.node b.k a.d b.body input output (x.branch.visits a.f)
      (x.branch.body.requests a.f) limit (64+96*b.allowance N) := by
  have room := b.room N
  have large := cap.mono room.1
  have token := hint.trans room.2.1
  have reply := rep.trans room.2.2.1
  have first := b.pass.probe_bound large token probe
  have last := b.pass.pull_bound large reply token pull
  have hn : 1 ≤ N := (by decide : 1 ≤ 2).trans cap.two
  have h := x.run b.exit hn prep (space limit (b.allowance N))
  have exec := h.weaken le_rfl (room.2.2.2.trans (b.step N))
  exact ⟨last.2,b.pass.pass.nonempty (token.trans (b.step N)) (reply.trans (b.step N))
    first exec last.1⟩

theorem probe_eq : (v.slot q).probe = true :: (v.call q).word.input := by
  simp only [RowTrial.Slot.probe,RowTrial.Case.question,Call.word,call,slot]
  rfl

theorem answer_eq (y : (v.slot q).Reply) :
    (v.slot q).answer y = (v.call q).word.reply y := by
  simp only [RowTrial.Slot.answer,RowTrial.Slot.request,Call.word,visibleUpper,call,slot]
  rfl

theorem meeting (impl : RowTrial.Gives t.rates b.k b.pass)
    (hp : b.power = Invocation.rowExitPower t) (hN : v.a.credit ≤ N)
    (hlen : (v.slot q).input.length ≤ b.state N) (limit : ℕ) :
    (v.finish (some q)).answer.length ≤ b.allowance N ∧
    Run v.site.visible v.site.P v.site.f v.site.node b.k v.d b.body (v.slot q).input
      (v.finish (some q)).answer (v.finish (some q)).visits (v.finish (some q)).asks
      limit (64+96*b.allowance N) := by
  simp only [finish]
  have hp₁ := impl.probe (v.slot q)
  have hp₂ := impl.pull (v.slot q) ((v.call q).branch.body.run v.site.f)
  rw [v.probe_eq] at hp₁
  rw [v.answer_eq] at hp₂
  exact run_meeting (b := b) (v.call q) (v.slot q).input
    ((v.slot q).output ((v.call q).branch.body.run v.site.f)) (v.a.rowCapacity hN)
    (v.prepared q hp hN) (v.answer_size q hp hN) hlen hp₁ hp₂ limit

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

