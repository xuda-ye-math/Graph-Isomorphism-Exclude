module

public import GIMachine.First.Compiler.Wire
public import GIMachine.WindowInput.Rename

@[expose] public section

/-!
# Decoding the cell result without touching the caller's counters

The ordinary coset decoder is relocated away from registers zero,
two and eight. The result is pushed onto register one and the caller's
suffix remains in place. Register ten holds the compiled reply.
-/

namespace GI.RAM.First.Compiler

open GI.Faithful Stacks.Compiler

def decodeCost (p m : ℕ) := 306*(p+1)^3 + 300*(p+1)^3*m + 58

theorem raw_decode {p : ℕ} (r : Option (GeneratorCoset (Window.Table p))) (m : ℕ)
    (hl : ∀ z, r = some z → z.generators.length ≤ m)
    (s : State) (h : s.reg 0 = wire Output (answer r)) (he : Window.ready s) :
    RunsTo Window.readReply s
      ((s.set 0 []).set 1 ((Payload.cosetCodec p).option.put r ++ s.reg 1))
      (decodeCost p m) := by
  cases r with
  | none =>
    have hr := Window.absent_run s [] (by rw [List.append_nil]; exact h)
    exact hr.mono (by unfold decodeCost; omega)
  | some z =>
    rw [answer_some] at h
    have hr := Window.readReply_some z.rep⁻¹ z.generators s [] (by rw [List.append_nil]; exact h) he
    rw [Window.packet,inv_inv] at hr
    exact hr.mono (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (hl z rfl)) _) _)

def names : Equiv.Perm ℕ :=
  (Equiv.swap 0 10).trans ((Equiv.swap 2 11).trans (Equiv.swap 8 12))

def decode := Window.readReply.rename names.symm

def space (s : State) :=
  ∀ t, 3 ≤ t → t ≤ 12 → t ≠ 8 → t ≠ 9 → s.reg t = []

theorem ready {s : State} (h : space s) : Window.ready (s.rename names) := by
  exact ⟨⟨⟨⟨h 11 (by decide) (by decide) (by decide) (by decide),
    h 3 (by decide) (by decide) (by decide) (by decide),
    h 4 (by decide) (by decide) (by decide) (by decide)⟩,
    h 5 (by decide) (by decide) (by decide) (by decide)⟩,
    h 6 (by decide) (by decide) (by decide) (by decide)⟩,
    h 7 (by decide) (by decide) (by decide) (by decide),
    h 12 (by decide) (by decide) (by decide) (by decide)⟩

theorem relocated {p : ℕ} (r : Option (GeneratorCoset (Window.Table p))) (m : ℕ)
    (hl : ∀ z, r = some z → z.generators.length ≤ m)
    (s : State) (h : s.reg 10 = wire Output (answer r)) (he : Window.ready (s.rename names)) :
    RunsTo decode s
      ((s.set 10 []).set 1 ((Payload.cosetCodec p).option.put r ++ s.reg 1))
      (decodeCost p m) := by
  have hr := (raw_decode r m hl (s.rename names) h he).rename names.symm
  rw [State.rename_set,State.rename_set,State.rename_symm] at hr
  exact hr

theorem decode_run {p : ℕ} (r : Option (GeneratorCoset (Window.Table p))) (m : ℕ)
    (hl : ∀ z, r = some z → z.generators.length ≤ m)
    (s : State) (hd : space s) :
    RunsTo decode (s.set 10 (wire Output (answer r)))
      (s.set 1 ((Payload.cosetCodec p).option.put r ++ s.reg 1))
      (decodeCost p m) := by
  have hr := relocated r m hl (s.set 10 (wire Output (answer r))) (State.set_here ..)
    (ready hd : Window.ready (s.rename names))
  rw [State.set_set,State.set_other _ (show 1 ≠ 10 by decide),
    State.set_eq _ (hd 10 (by decide) (by decide) (by decide) (by decide))] at hr
  exact hr

theorem decode_bound (p x m : ℕ) :
    decodeCost p (x*(2*m)) ≤ volume p x m ^ 6 := by
  unfold decodeCost volume
  ring_nf
  omega

end GI.RAM.First.Compiler
