module

public import GIMachine.First.Request.Pair
public import GIMachine.WindowInput.List

@[expose] public section

/-!
# Serializing the visible pair list

A count from the packet drives the loop. Register twenty-seven receives
the complete tagged list in the original order, including repetitions.
-/

namespace GI.RAM.First.Request

open Window WindowInput

variable {p x : ℕ}

def pairs (ps : List (Window.Table p × Window.Table x)) := ps.flatMap pairBits

def packed (ps : List (Window.Table p × Window.Table x)) := tagged 10 pairWire ps

def width (p x m : ℕ) := (12 + 64*(p+x+1)^2)*m

theorem stream_length (ps : List (Window.Table p × Window.Table x)) :
    (stream pairWire ps).length ≤ width p x ps.length :=
  stream_bound _ _ _ fun g _ => pairWire_length g

def loop := Program.loop (.nonempty 15) (.seq pair (.op (.pop 15)))

theorem loop_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = pairs ps ++ w) (he : emptyTable s) (h₁₄ : s.reg 14 = [])
    (hc : s.reg 15 = ones ps.length) :
    RunsTo loop s (((s.set 0 w).set 15 []).set 16 ((stream pairWire ps).reverse ++ s.reg 16))
      (1253*(p+x+1)^4*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 15 = [] at hc
    simp only [stream_nil,List.reverse_nil,List.nil_append,State.set_eq _ h,
      State.set_eq _ hc,State.set_id,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons g ps ih =>
    change s.reg 0 = (pairBits g ++ pairs ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hs := (pair_run g _ s h he h₁₄).seq (Executes.op _ (.pop 15)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at hs
    have hr := RunsTo.loop_step (b := .nonempty 15) (by simp [Test.eval,hc]) hs
      (ih _ (by simp) he (by simp [h₁₄]) (by simp))
    simp (disch := decide) only [State.set_here,set_order,State.set_set] at hr
    rw [stream_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    exact hr.mono (by have : 0 < (p+x+1)^4 := by positivity
                      omega)

def serialize := Program.seq (.seq (readUnary 0 15) loop)
  (.seq (nilTag 27) (transfer 16 27))

theorem serialize_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put ps.length ++ (pairs ps ++ w))
    (hd : emptyList s) (h₂₇ : s.reg 27 = []) :
    RunsTo serialize s ((s.set 0 w).set 27 (packed ps)) (1700*(p+x+1)^4*ps.length+32) := by
  obtain ⟨ht,h₁₄,h₁₅,h₁₆⟩ := hd
  have hc := readUnary_exec s (show 0 ≠ 15 by decide) _ _ h
  rw [h₁₅,List.append_nil] at hc
  have hs := hc.within.seq (loop_run ps w _ (by simp) ht (by simp [h₁₄]) (by simp))
  simp (disch := decide) only [set_order,State.set_set,State.set_other,h₁₆,List.append_nil] at hs
  rw [State.set_eq _ (show (s.set 0 w).reg 15 = [] from h₁₅)] at hs
  have hr := hs.seq ((nilTag_run 27 _).seq
    (transfer_exec _ (show 16 ≠ 27 by decide) (stream pairWire ps).reverse (by simp)).within)
  simp (disch := decide) only [set_order,State.set_set,State.set_other,State.set_here,
    List.length_reverse,List.reverse_reverse,h₂₇,List.append_nil] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 16 = [] from h₁₆)] at hr
  rw [packed,joined]
  refine hr.mono ?_
  have hb := stream_length ps
  unfold width at hb
  generalize hu' : p+x+1 = u at hb ⊢
  have hu : 1 ≤ u := by omega
  have ht₁ := Nat.mul_le_mul_right ps.length (Nat.pow_le_pow_right hu (by decide : 2 ≤ 4))
  have ht₂ := Nat.le_mul_of_pos_left ps.length (Nat.pow_pos hu (n := 4))
  rw [Nat.add_mul,Nat.mul_assoc 64] at hb
  rw [Nat.mul_assoc 1253,Nat.mul_assoc 1700]
  omega

end GI.RAM.First.Request
