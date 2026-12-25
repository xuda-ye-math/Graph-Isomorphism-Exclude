module

public import GIMachine.WindowInput.Permutation
public import GIMachine.Window.Generators

@[expose] public section

/-!
# Generator records in the input order

The serialized generator list is a list, not an array. A separate stack
holds its reversed stream until a single transfer restores the order.
-/

namespace GI.RAM.WindowInput

open Window

variable {n : ℕ}

def generator := Program.seq (.seq encodePerm (consTag 14)) (transfer 14 16)

theorem generator_run (p : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (hd : emptyTable s)
    (h₁₄ : s.reg 14 = []) :
    RunsTo generator s ((s.set 0 w).set 16
      ((cell both p).reverse ++ s.reg 16)) (650*(n+1)^4) := by
  have hg := (encodePerm_run p w s h hd).seq (consTag_run 14 _)
  rw [State.set_here,h₁₄,List.append_nil,State.set_set] at hg
  have he := hg.seq (transfer_exec _ (show 14 ≠ 16 by decide) (cell both p)
    (State.set_here ..)).within
  simp (disch := decide) only [State.set_other,State.set_set] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 14 = [] from h₁₄)] at he
  refine he.mono ?_
  rw [cell,List.length_append,Codec.nat_length]
  have hb := both_bound p
  ring_nf at hb ⊢
  omega

def generatorLoop := Program.loop (.nonempty 15) (.seq generator (.op (.pop 15)))

theorem generatorLoop_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = records ps ++ w) (hd : emptyTable s) (h₁₄ : s.reg 14 = [])
    (h₁₅ : s.reg 15 = ones ps.length) :
    RunsTo generatorLoop s (((s.set 0 w).set 15 []).set 16
      ((stream both ps).reverse ++ s.reg 16)) (653*(n+1)^4*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 15 = [] at h₁₅
    simp only [stream_nil,List.reverse_nil,List.nil_append,State.set_eq _ h,State.set_eq _ h₁₅,
      State.set_id,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,h₁₅])).within
  | cons p ps ih =>
    change s.reg 0 = ((Codec.permutation n).put p ++ records ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at h₁₅
    have hs := (generator_run p _ s h hd h₁₄).seq (Executes.op _ (.pop 15)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,h₁₅,List.tail_cons] at hs
    have he := RunsTo.loop_step (b := .nonempty 15) (by simp [Test.eval,h₁₅]) hs
      (ih _ (by simp) hd (by simp [h₁₄]) (by simp))
    simp (disch := decide) only [State.set_here,set_order,State.set_set] at he
    rw [stream_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    refine he.mono ?_
    have : 0 < (n+1)^4 := by positivity
    omega

end GI.RAM.WindowInput
