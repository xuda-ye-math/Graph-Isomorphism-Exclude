module

public import Isomorphism.First.Quartic.Ordinary.Suspension.External

@[expose] public section

/-!
# Composition of a suspended call and its continuation

A prefix that ends inside a child never executes its parent's remaining
instructions. If the child completes, its returned word and saved state
fit the original capacity with the remaining fuel.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

variable {c : Control k} {h : Head} {e : Call} {w y : Bits} {l : Log} {n m : ℕ}

theorem cut_log {a b pre rest : Log} (he : a ++ b = pre ++ rest) :
    (∃ q, pre = a ++ q ∧ b = q ++ rest) ∨
      ∃ z q, a = pre ++ z :: q ∧ rest = z :: (q ++ b) := by
  rcases List.append_eq_append_iff.mp he with h | ⟨r,ha,hr⟩
  · exact .inl h
  cases r with
  | nil =>
    rw [List.append_nil] at ha
    rw [List.nil_append] at hr
    exact .inl ⟨[],by rw [List.append_nil,ha],by rw [List.nil_append,hr]⟩
  | cons z q => exact .inr ⟨z,q,ha,hr⟩

theorem pay_two (a : ℕ) {i j q : ℕ} (h : 1 + i + j ≤ q) :
    a + a * i + a * j ≤ a * q := by
  simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left a h

theorem nested {f : ℕ} (hs : Ready k d s) (run : Emits k d B h e w n)
    (tag : e.child = true) (child : Solves c B s (.start e.arg) e.reply e.log f)
    (next : Solves c B s (.next e w) y l m) :
    Solves c B s h y (e.log ++ l) (n+1+f+m) := by
  intro pre rest split tail ht r cap ok
  obtain ⟨ha,hw⟩ := limits hs run
  have hn : n ≤ cap := by have := ok.time; omega
  have hb := ok.slot
  have hsaved := ok.saved
  have hstep (a : Bits) : Segment c B (h.live k s a r.stack)
      (initial k s a (push w r.stack) e.arg) (price cap) := by
    have ctrl := c.descend s hs.quiet a r.stack e.arg w
    rw [← tag] at ctrl
    exact emit_step hs a r.stack run ctrl hn (by omega)
  rcases cut_log split with ⟨u,rfl,hu⟩ | ⟨z,q,hq,rfl⟩
  · rw [tape_append,List.length_append] at hb
    have fit₁ : Fits cap f (.start e.arg) (.parent w r.stack) e.log := by
      constructor <;> simp only [Head.word,Head.saved,Caller.size,List.length_nil] <;> omega
    obtain ⟨v,hv,out,hg⟩ := child e.log [] (List.append_nil _).symm (tape u ++ tail)
      (by simp) (.parent w r.stack) cap fit₁
    change v = resumed k s (tape u ++ tail) r.stack e.reply w at out
    subst v
    have hy := hg rfl
    rw [Head.word] at hy
    have fit₂ : Fits cap m (.next e w) r u := by
      refine ⟨?_,?_,ok.parent⟩ <;> simp only [Head.word,Head.saved] <;> omega
    obtain ⟨t,steps,result,grow⟩ := next u rest hu tail ht r cap fit₂
    rw [tape_append,List.append_assoc]
    refine ⟨t,(((hstep _).trans hv).trans steps).mono (pay_two _ (by omega)),result,fun hr => ?_⟩
    have h := grow hr
    rw [Head.word] at h
    rw [List.length_append]
    omega
  · have he := ht (by simp)
    subst tail
    have fit : Fits cap f (.start e.arg) (.parent w r.stack) pre := by
      constructor <;> simp only [Head.word,Head.saved,Caller.size,List.length_nil] <;> omega
    obtain ⟨t,steps,out,_⟩ := child pre (z :: q) hq [] (by simp) (.parent w r.stack) cap fit
    exact ⟨t,((hstep _).trans steps).mono (pay_step _ (by omega)),out,by simp⟩

end GI.Quartic.OrdinaryRAM.Suspension
