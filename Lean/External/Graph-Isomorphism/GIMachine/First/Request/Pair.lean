module

public import GIMachine.WindowInput.Generators

@[expose] public section

/-!
# Serializing one numbered graph generator

The two actions are kept correlated. The first permutation starts a
new list cell. The second continues the same cell. Both include their
inverse tables.
-/

namespace GI.RAM.First.Request

open Window WindowInput

variable {p x : ℕ}

def pairBits (g : Window.Table p × Window.Table x) :=
  (Codec.permutation p).put g.1 ++ (Codec.permutation x).put g.2

def pairWire (g : Window.Table p × Window.Table x) := both g.1 ++ both g.2

theorem pairWire_length (g : Window.Table p × Window.Table x) :
    (pairWire g).length ≤ 64*(p+x+1)^2 := by
  rw [pairWire,List.length_append]
  apply (Nat.add_le_add (both_bound g.1) (both_bound g.2)).trans
  ring_nf
  omega

def addSecond := Program.seq encodePerm (transfer 14 16)

theorem addSecond_run (g : Window.Table x) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation x).put g ++ w)
    (he : emptyTable s) (h₁₄ : s.reg 14 = []) :
    RunsTo addSecond s ((s.set 0 w).set 16 ((both g).reverse ++ s.reg 16)) (570*(x+1)^4) := by
  have hp := encodePerm_run g w s h he
  rw [h₁₄,List.append_nil] at hp
  have hr := hp.seq (transfer_exec _ (show 14 ≠ 16 by decide) _ (State.set_here ..)).within
  simp (disch := decide) only [State.set_set,State.set_other] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 14 = [] from h₁₄)] at hr
  refine hr.mono ?_
  have hb := both_bound g
  ring_nf at hb ⊢
  omega

def pair := Program.seq WindowInput.generator addSecond

theorem pair_run (g : Window.Table p × Window.Table x) (w : Bits) (s : State)
    (h : s.reg 0 = pairBits g ++ w) (he : emptyTable s) (h₁₄ : s.reg 14 = []) :
    RunsTo pair s ((s.set 0 w).set 16 ((WindowInput.cell pairWire g).reverse ++ s.reg 16))
      (1250*(p+x+1)^4) := by
  rw [pairBits,List.append_assoc] at h
  have hr := (generator_run g.1 _ s h he h₁₄).seq
    (addSecond_run g.2 w _ (by simp) he (by simp [h₁₄]))
  simp (disch := decide) only [State.set_set,State.set_here,set_order] at hr
  rw [WindowInput.cell,pairWire,← List.append_assoc,List.reverse_append,List.append_assoc]
  refine hr.mono ?_
  have hp := Nat.pow_le_pow_left (by omega : p+1 ≤ p+x+1) 4
  have hx := Nat.pow_le_pow_left (by omega : x+1 ≤ p+x+1) 4
  have : 0 < (p+x+1)^4 := by positivity
  omega

end GI.RAM.First.Request
