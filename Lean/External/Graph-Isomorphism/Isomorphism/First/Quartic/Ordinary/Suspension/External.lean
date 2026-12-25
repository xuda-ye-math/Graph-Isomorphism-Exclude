module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Interval

@[expose] public section

/-!
# External calls consume the next tape frame or stop

At the first unavailable answer only the outgoing request is exposed.
That branch uses no fact about the size or contents of the missing reply.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

variable {c : Control k} {h : Head} {e : Call} {w y : Bits} {l : Log} {n m : ℕ}

theorem pay_step (a : ℕ) {i j : ℕ} (h : 1 + i ≤ j) : a + a * i ≤ a * j := by
  simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left a h

theorem tape_cons (x y : Bits) (l : Log) :
    tape ((x,y) :: l) = Driver.frame y ++ tape l := rfl

theorem outside (hs : Ready k d s) (run : Emits k d B h e w n)
    (tag : e.child = false) (next : Solves c B s (.next e w) y l m) :
    Solves c B s h y ((e.arg,e.reply) :: l) (n+1+m) := by
  intro pre rest split tail ht r cap ok
  have hn : n ≤ cap := by have := ok.time; omega
  cases pre with
  | nil =>
    change (e.arg,e.reply) :: l = rest at split
    subst rest
    have he := ht (by simp)
    subst tail
    have ctrl := c.interrupt s hs.quiet r.stack e.arg w
    rw [← tag] at ctrl
    refine ⟨stopped k s [] r.stack (true :: e.arg) w,?_,⟨r.stack,w,rfl⟩,by simp⟩
    exact (emit_step hs [] r.stack run ctrl hn (by omega)).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  | cons z pre =>
    rw [List.cons_append,List.cons.injEq] at split
    obtain ⟨rfl,he⟩ := split
    have hb := ok.slot
    rw [tape_cons,List.length_append,Driver.frame_length] at hb
    obtain ⟨ha,hw⟩ := limits hs run
    have fits : Fits cap m (.next e w) r pre := by
      refine ⟨?_,?_,ok.parent⟩
      · change e.reply.length + _ + _ ≤ _
        omega
      · change w.length + _ ≤ _
        have := ok.saved
        omega
    obtain ⟨t,steps,out,grow⟩ := next pre rest he tail ht r cap fits
    have ctrl := c.consume s hs.quiet (tape pre ++ tail) r.stack e.arg e.reply w
    rw [← tag] at ctrl
    have step := emit_step hs _ _ run ctrl hn (by omega)
    rw [tape_cons,List.append_assoc]
    refine ⟨t,(step.trans steps).mono (pay_step _ (by omega)),out,fun hr => ?_⟩
    have hg := grow hr
    rw [Head.word] at hg
    rw [List.length_append,Driver.frame_length]
    omega

end GI.Quartic.OrdinaryRAM.Suspension
