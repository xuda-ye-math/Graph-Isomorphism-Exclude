module

public import GIMachine.WindowInput.Generators

@[expose] public section

/-!
# Completing the generator list

The count in the local codec determines the loop length. The emitted
nil marker is present even when there are no generators.
-/

namespace GI.RAM.WindowInput

open Window

variable {n : ℕ}

def emptyList (s : State) :=
  emptyTable s ∧ s.reg 14 = [] ∧ s.reg 15 = [] ∧ s.reg 16 = []

def encodeList := Program.seq (.seq (readUnary 0 15) generatorLoop)
  (.seq (nilTag 1) (transfer 16 1))

theorem encodeList_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).list.put ps ++ w) (hd : emptyList s) :
    RunsTo encodeList s ((s.set 0 w).set 1 (tagged 10 both ps ++ s.reg 1))
      (880*(n+1)^4*ps.length + 32) := by
  obtain ⟨ht,h₁₄,h₁₅,h₁₆⟩ := hd
  change s.reg 0 = (Codec.nat.put ps.length ++ records ps) ++ w at h
  rw [List.append_assoc] at h
  have hr := readUnary_exec s (show 0 ≠ 15 by decide) _ _ h
  rw [h₁₅,List.append_nil] at hr
  have hs := hr.within.seq (generatorLoop_run ps w _ (by simp) ht (by simp [h₁₄]) (by simp))
  simp (disch := decide) only [set_order,State.set_set,State.set_other,h₁₆,List.append_nil] at hs
  rw [State.set_eq _ (show (s.set 0 w).reg 15 = [] from h₁₅)] at hs
  have he := hs.seq ((nilTag_run 1 _).seq
    (transfer_exec _ (show 16 ≠ 1 by decide) (stream both ps).reverse (by simp)).within)
  simp (disch := decide) only [set_order,State.set_set,State.set_other,State.set_here,
    List.length_reverse,List.reverse_reverse] at he
  rw [State.swap_set _ (show 1 ≠ 16 by decide),State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 16 = [] from h₁₆)] at he
  rw [joined,List.append_assoc]
  refine he.mono ?_
  have hb := stream_bound both ps (32*(n+1)^2) (fun p _ => both_bound p)
  ring_nf at hb ⊢
  omega

end GI.RAM.WindowInput
