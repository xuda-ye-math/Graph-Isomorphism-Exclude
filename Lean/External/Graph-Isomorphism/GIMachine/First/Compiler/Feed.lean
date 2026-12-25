module

public import GIMachine.First.Compiler.Block
public import GIMachine.First.Compiler.Decoder

@[expose] public section

/-!
# A single exact bit-machine call for the first table

The request in register nine is consumed. The local optional coset
is prepended to register one, including all repeated generators.
The statement restores every other register and the memory.
-/

noncomputable section

namespace GI.RAM.First.Compiler

open GI.Faithful

def feed (C : CellSolver) (k : ℕ) := Program.seq (block C k) decode

theorem total (C : CellSolver) (k p x m : ℕ) :
    1 + factor C k * volume p x m ^ exponent C + decodeCost p (x*(2*m)) ≤
      fee C k * volume p x m ^ exponent C := by
  have hh : 6 ≤ exponent C := by unfold exponent; omega
  have hu := (decode_bound p x m).trans (Nat.pow_le_pow_right (volume_pos p x m) hh)
  have hv : 0 < volume p x m ^ exponent C := Nat.pow_pos (volume_pos _ _ _)
  rw [fee,Nat.add_mul]
  omega

theorem feed_run {p x : ℕ} (C : CellSolver) (k : ℕ)
    (ps : List (Window.Table p × Window.Table x)) (i j : Fin x) (s : State)
    (hs : s.reg 9 = Window.numeral i.val ++ (Window.numeral j.val ++ Request.args ps))
    (hd : ∀ t, 3 ≤ t → t ≤ 12 → t ≠ 8 → t ≠ 9 → s.reg t = [])
    (hf : ∀ t, 30+k ≤ t → s.reg t = []) :
    RunsTo (feed C k) s
      ((s.set 9 []).set 1 ((Payload.cosetCodec p).option.put (transport ps i j) ++ s.reg 1))
      (fee C k * volume p x ps.length ^ exponent C) := by
  have hp : (ports k).ready (s.set 9 []) := by
    refine ⟨State.set_here ..,hd 10 (by decide) (by decide) (by decide) (by decide),?_⟩
    intro t ht
    change 30+k ≤ t at ht
    rw [State.set_other _ (by omega : t ≠ 9)]
    exact hf _ ht
  have he : space (s.set 9 []) := by
    intro t ht hu h8 h9
    rw [State.set_other _ h9]
    exact hd t ht hu h8 h9
  have hr := (block_run C k ps i j hp).seq
    (decode_run _ _ (transport_length ps i j) _ he)
  rw [State.set_set,State.set_eq _ hs,State.set_other _ (show 1 ≠ 9 by decide)] at hr
  exact hr.mono (total C k p x ps.length)

end GI.RAM.First.Compiler
