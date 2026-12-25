module

public import Isomorphism.First.Quartic.Ordinary.Ports.Machine
public import GIMachine.Table.SingleExponential.Startup
public import GITheory.Bound.SingleExponential.Scale

@[expose] public section

/-!
# The physical ports of the prescribed kernel traversal

Register 26 contains the input degree. The two varying inputs are the
original frame and the unframed short reply. Compute the unary power
of two from the degree, and clear both scratch inputs after evaluating
the word formula. The numerical fee is used only in the proof.
-/

noncomputable section

namespace GI.SingleExponential.Frames.Port

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion
open GI.Quartic.Large.Linear (erase)
open GI.Quartic.Large.Linear.Engine.Adapter (port price)

variable {α : Type} (d : α → ℕ) (v y : α → Bits)

def context : Context α where
  Key := Fin 4
  val k i :=
    match k.val with
    | 0 => v i
    | 1 => y i
    | 2 => ones (workScale (d i))
    | _ => Codec.nat.put (d i)

theorem source : Word (context d v y) v := Word.input (context d v y) (0 : Fin 4)
theorem reply : Word (context d v y) y := Word.input (context d v y) (1 : Fin 4)
theorem work : Num (context d v y) (fun i => workScale (d i)) := Word.input (context d v y) (2 : Fin 4)

theorem degree : Num (context d v y) d := by
  have h : Word (context d v y) (fun i => Codec.nat.put (d i)) := Word.input (context d v y) (3 : Fin 4)
  exact h.headField.congr fun i => by simpa only [List.append_nil] using field_zero (d i) []

def ready (i : α) (s : State) :=
  ((s.set 0 (v i)).set 1 (y i)).set 2 (ones (workScale (d i)))

variable {k : ℕ} {s : State}

theorem inputs (i : α) (hd : s.reg 26 = Codec.nat.put (d i)) :
    ∀ a : Fin 4, (ready d v y i s).reg (port a) = (context d v y).val a i := by
  intro a
  fin_cases a
  · rfl
  · rfl
  · rfl
  · exact hd

theorem sizes (i : α) (fee : ℕ) (hs : workScale (d i) ≤ fee) :
    ∀ a : Fin 4, ((context d v y).val a i).length ≤
      1+d i+fee+(v i).length+(y i).length := by
  intro a
  fin_cases a
  · change (v i).length ≤ _
    omega
  · exact Nat.le_add_left _ _
  · change (ones (workScale (d i))).length ≤ _
    rw [ones_length]
    omega
  · change (Codec.nat.put (d i)).length ≤ _
    rw [Codec.nat_length]
    omega

theorem free (i : α) (hs : Ports (6+k) s) :
    ∀ a, 32+k ≤ a → (ready d v y i s).reg a = [] := by
  intro a ha
  rw [ready,State.set_other _ (by omega : a ≠ 2),State.set_other _ (by omega : a ≠ 1),
    State.set_other _ (by omega : a ≠ 0)]
  exact hs.2 a (by omega)

theorem release (i : α) (hs : Ports (6+k) s) (out : Bits) :
    RunsTo (.seq (clear 2) (clear 1)) ((ready d v y i s).set 0 out) (s.set 0 out)
      (1+(2*workScale (d i)+1)+(2*(y i).length+1)) := by
  rw [ready,State.swap_set _ (by decide : 2 ≠ 0),State.swap_set _ (by decide : 1 ≠ 0),
    State.set_set]
  have a := erase ((s.set 0 out).set 1 (y i)) 2 (by simp [hs.1 2 (by decide)])
    (ones (workScale (d i)))
  rw [ones_length] at a
  exact a.seq (erase (s.set 0 out) 1 (by simp [hs.1 1 (by decide)]) (y i))

variable (out : α → Bits)

structure Machine (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ i (fee : ℕ), workScale (d i) ≤ fee →
    ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put (d i) →
    RunsTo code ((s.set 0 (v i)).set 1 (y i)) (s.set 0 (out i))
      (A*(2+d i+fee+(v i).length+(y i).length)^b)

theorem compile (k : ℕ) (h : Word (context d v y) out) :
    Nonempty (Machine d v y out k) := by
  obtain ⟨p,_,⟨C,e,hC⟩,run⟩ := h.assign port (base := 32+k) (dst := 0)
    (by intro i; unfold port; split <;> omega) (by omega)
  let f := TableScale.startup TableScale.work k
  refine ⟨⟨.seq f.code (.seq p (.seq (clear 2) (clear 1))),
    10+f.A+C,1+f.b+e,?_⟩⟩
  intro i fee hfee s hs hd
  let z := (s.set 0 (v i)).set 1 (y i)
  have high : ∀ a, 32+k ≤ a → z.reg a = [] := by
    intro a ha
    unfold z
    rw [State.set_other _ (by omega : a ≠ 1),State.set_other _ (by omega : a ≠ 0)]
    exact hs.2 a (by omega)
  have start := f.run (d i) z hd (hs.1 2 (by decide)) (hs.1 3 (by decide))
    (hs.1 4 (by decide)) high
  have bound := sizes d v y i fee hfee
  have step := run (ready d v y i s) i _ (inputs d v y i hd) bound
    (by change (v i).length ≤ _; exact bound 0) (free d v y i hs)
  have done := release d v y i hs (out i)
  exact (start.seq ((step.mono (hC _)).seq done)).mono (price _ _ _ _ _ _ _ hfee)

def machine (k : ℕ) (h : Word (context d v y) out) : Machine d v y out k :=
  Classical.choice (compile d v y out k h)

theorem Machine.single {d : α → ℕ} {v out : α → Bits}
    (m : Machine d v (fun _ => []) out k) (i : α) (fee : ℕ) (h : workScale (d i) ≤ fee)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put (d i)) :
    RunsTo m.code (s.set 0 (v i)) (s.set 0 (out i)) (m.A*(2+d i+fee+(v i).length)^m.b) := by
  have r := m.run i fee h s hs hd
  rwa [State.set_eq _ (show (s.set 0 (v i)).reg 1 = [] from hs.1 1 (by decide))] at r

end GI.SingleExponential.Frames.Port
