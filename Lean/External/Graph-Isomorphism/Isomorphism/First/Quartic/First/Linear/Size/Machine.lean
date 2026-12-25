module

public import Isomorphism.First.Quartic.First.Linear.Dispatch
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# Running a two-input formula at the replay ports

The formula reads the unary degree and the input word, then writes
to a temporary register. The cost of erasing the input and moving the
result is included. Formula evaluation pays for all output bits.
-/

namespace GI.Quartic.Large.Linear.Size

open GI.RAM GI.RAM.FrameTable.Promotion GI.RAM.Formula

def context : Context (ℕ × Bits) where
  Key := Bool
  val i x := if i then Codec.nat.put x.1 else x.2

def port (i : Bool) : ℕ := if i then 26 else 0

theorem degree : Num context Prod.fst := by
  apply (Word.input context true).headField.congr
  intro x
  change field (Codec.nat.put x.1) 0 = x.1
  simpa using field_zero x.1 []

theorem source : Word context Prod.snd := Word.input context false

structure Machine (k : ℕ) (f : ℕ → Bits → Bits) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (d : ℕ) (v : Bits) (s : State), Ports (6+k) s → s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 v) (s.set 0 (f d v)) (A*(2+d+v.length)^b)

def close (p : Program) := Program.seq p (.seq (clear 0) (move 1 0))

theorem close_run {k A b d : ℕ} {v out : Bits} {s : State} {p : Program}
    (hs : Ports (6+k) s)
    (hp : RunsTo p (s.set 0 v) ((s.set 0 v).set 1 out) (A*(2+d+v.length)^b)) :
    RunsTo (close p) (s.set 0 v) (s.set 0 out) ((10+11*A)*(2+d+v.length)^(1+b)) := by
  have h := Driver.register_length hp 1
  rw [State.set_here,State.set_other _ (by decide : 1 ≠ 0),hs.1 1 (by decide),
    List.length_nil,Nat.zero_add] at h
  have e := erase (s.set 1 out) 0 (by simp [hs.1 0 (by decide)]) v
  rw [State.swap_set _ (by decide : 1 ≠ 0)] at e
  have t := move_empty s (show 1 ≠ 0 by decide) (by decide) (by decide) out
    (hs.1 1 (by decide)) (hs.1 0 (by decide)) (hs.1 19 (by decide))
  apply (hp.seq (e.seq t)).mono
  rw [Nat.add_mul,Nat.mul_assoc 11]
  have hu : 2+d+v.length ≤ (2+d+v.length)^(1+b) := Nat.le_self_pow (by omega) _
  have hm : A*(2+d+v.length)^b ≤ A*(2+d+v.length)^(1+b) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  omega

theorem machine {f : ℕ → Bits → Bits} (k : ℕ)
    (h : Word context (fun x => f x.1 x.2)) : Nonempty (Machine k f) := by
  obtain ⟨p,A,b,hp⟩ := h.compile port 1 (26+(6+k))
    (by intro i; cases i <;> simp [port]) (by omega) (by intro i; cases i <;> decide)
  refine ⟨⟨close p,10+11*A,1+b,?_⟩⟩
  intro d v s hs hd
  have u := hp (s.set 0 v) (d,v) (d+1+v.length)
    (by intro i; cases i <;> simp [port,context,hd])
    (by intro i; cases i <;> simp [context])
    (by
      intro j hj
      rw [State.set_other _ (by omega : j ≠ 0)]
      exact hs.2 _ hj)
  rw [State.set_other _ (by decide : 1 ≠ 0),hs.1 1 (by decide),List.append_nil,
    show d+1+v.length+1 = 2+d+v.length by omega] at u
  exact close_run hs u

end GI.Quartic.Large.Linear.Size
