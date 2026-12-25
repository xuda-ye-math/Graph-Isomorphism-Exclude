module

public import GIMachine.WindowInput.Entries
public import GIMachine.WindowInput.Rename

@[expose] public section

/-!
# From a unary permutation to one serialized array

The same finite loop can read from register one or from the private
table register thirteen. The two instances are register renamings.
-/

namespace GI.RAM.WindowInput

open Window

def encodeRow := Program.seq (readUnary 1 2) (.seq (nilTag 14) encodeEntries)

def tableNames := Equiv.swap (1 : ℕ) 13

def encodeForward := encodeRow.rename tableNames.symm

variable {n : ℕ} (p : Table n)

theorem encodeRow_run (s : State) (w : Bits) (h : s.reg 1 = (Codec.permutation n).put p ++ w)
    (h₂ : s.reg 2 = []) (hd : emptyDigits s) :
    RunsTo encodeRow s ((s.set 1 w).set 14 (table p ++ s.reg 14)) (100*(n+1)^3) := by
  rw [permutation_put,List.append_assoc,← labels_eq] at h
  have hr := readUnary_exec s (show 1 ≠ 2 by decide) n _ h
  rw [h₂,List.append_nil] at hr
  have he := hr.within.seq ((nilTag_run 14 _).seq
    (encodeEntries_run (values p) n (values_lt p) _ w (by simp) hd
      (by simp [values_length])))
  simp (disch := decide) only [State.set_other,State.set_here,set_order,State.set_set,
    values_length] at he
  rw [State.set_eq _ (show (s.set 1 w).reg 2 = [] from h₂)] at he
  rw [table,row,joined,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

theorem encodeForward_run (s : State) (h : s.reg 13 = (Codec.permutation n).put p)
    (h₂ : s.reg 2 = []) (hd : emptyDigits s) :
    RunsTo encodeForward s ((s.set 13 []).set 14 (table p ++ s.reg 14)) (100*(n+1)^3) := by
  have h₁ : (s.rename tableNames).reg 1 = (Codec.permutation n).put p ++ [] := by
    rw [List.append_nil]
    exact h
  have he := (encodeRow_run p (s.rename tableNames) [] h₁ h₂ hd).rename tableNames.symm
  rw [State.rename_set,State.rename_set,State.rename_symm] at he
  exact he

end GI.RAM.WindowInput
