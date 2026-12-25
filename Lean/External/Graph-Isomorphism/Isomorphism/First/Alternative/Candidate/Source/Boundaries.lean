module

public import Isomorphism.First.Alternative.Candidate.Source.Layout

@[expose] public section

/-!
# Entry and exit of an interval

On suspension the degree counter is prepended to the marked source
data. On resumption the wrapper consumes exactly this field. On
completion the counter is cleared and the driver's return bit is set.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct

variable {k d : ℕ} (a : Context k d)

theorem saved_parent (k : ℕ) : (buffer k).saved ≠ parent k := by
  change 29+k ≠ 31+k
  omega

theorem temp_parent (k : ℕ) : (buffer k).temp ≠ parent k := by
  change 30+k ≠ 31+k
  omega

theorem start_run (x : Faithful.Input d) :
    RunsTo (beginPacket k) (plain x.payload.encode a) (live x.degree x.payload.encode a)
      (12*x.degree+7) := by
  apply Executes.within
  apply retain_run _ x.degree ((Faithful.Payload.bodyCodec x.degree).put x.payload.data)
    (buffer k).saved_slot.symm (by change 0 ≠ 31+k; omega) (saved_parent k)
  · simp [plain,Registers.state,registers,Faithful.Payload.encode]
    rfl
  · exact plain_free a _ _ le_rfl
  · exact plain_free a _ _ (by change 29+k ≤ 31+k; omega)

theorem restart_run (n : ℕ) (word w : Bits) :
    RunsTo (resumePacket k) (staged k a.base a.tail word (saved n w))
      ((live n word a).set (buffer k).saved w) (4*n+3) := by
  have h := readUnary_exec ((plain word a).set (buffer k).saved (saved n w))
    (saved_parent k) n w (State.set_here ..)
  rw [State.set_set,State.set_other _ (saved_parent k).symm,
    plain_free a word _ (by change 29+k ≤ 31+k; omega),List.append_nil,
    State.swap_set _ (saved_parent k)] at h
  exact h.within

theorem return_run (n : ℕ) (word : Bits) :
    RunsTo (finishPacket k) (live n word a)
      (registers.returned a.base word a.tail) (2*n+4) := by
  have h := clear_exec (live n word a) (parent k) (ones n) (State.set_here ..)
  simp only [live,State.set_set,ones_length,State.set_eq _
    (plain_free a word (parent k) (by change 29+k ≤ 31+k; omega))] at h
  have f := Executes.op (plain word a) (.push registers.mode false)
  have hm : (plain word a).reg registers.mode = [] :=
    (registers.state_mode _ _ _).trans a.ready.1.1
  simp only [Op.apply,Op.cost,hm] at f
  have low : Test.eval (live n word a) (.top (buffer k).temp) = false := by
    simp [Test.eval,live_clean]
  rw [show 2*n+4 = 1+(1+(2*n+1)+1) by omega]
  exact (Executes.choose_no low (h.seq f)).within

theorem suspend_run (n : ℕ) (word w : Bits) :
    RunsTo (finishPacket k)
      (((live n word a).set (buffer k).saved w).set (buffer k).temp [true])
      (pending k a.base a.tail word (saved n w)) (5*n+4) := by
  let s := ((live n word a).set (buffer k).saved w).set (buffer k).temp [true]
  have hp : s.reg (parent k) = ones n := by
    simp [s,live,(temp_parent k).symm,(saved_parent k).symm]
  have hs : s.reg (buffer k).saved = w := by simp [s,(buffer k).saved_temp]
  have h := prependUnary_exec s (saved_parent k).symm n hp
  rw [hs] at h
  have he : s.set (parent k) [] = ((plain word a).set (buffer k).saved w).set
      (buffer k).temp [true] := by
    unfold s
    rw [State.swap_set _ (temp_parent k),State.swap_set _ (saved_parent k)]
    rw [live,State.set_set,State.set_eq _
      (plain_free a word (parent k) (by change 29+k ≤ 31+k; omega))]
  rw [he,State.swap_set _ (buffer k).saved_temp.symm,State.set_set] at h
  have high : Test.eval s (.top (buffer k).temp) = true := by simp [Test.eval,s]
  rw [show 5*n+4 = 1+(5*n+3) by omega]
  exact (Executes.choose_yes high h).within

end GI.Graph.FirstPlans.Alternative.Candidate.Source
