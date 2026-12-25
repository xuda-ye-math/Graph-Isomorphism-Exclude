module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Prefix
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Control
public import GIMachine.Graph.Rooted.Formula.Assign

@[expose] public section

/-!
# A local word program in the comparison controller

Register zero holds the record. Register 26 is the original degree.
The program first computes the work scale from that degree and prepends
it to the record. The formula then reads just the padded record and
the degree, preserving the enclosing continuation in register 34 + k.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

def size (d : ℕ) (v : Bits) := 2+d+(Scales.mk d).W+Timing.work d+v.length

structure Code where
  program : Program
  A : ℕ
  b : ℕ

def Code.fee (r : Code) (n : ℕ) := r.A*n^r.b

def Code.Runs (r : Code) (k d : ℕ) (v out : Bits) : Prop :=
  Local k d r.program v out (r.fee (size d v))

namespace Code

variable {α : Type} (d : α → ℕ) (input : α → Bits)

def ports : Formula.Context α where
  Key := Bool
  val key i := if key then Codec.nat.put (d i) else Codec.nat.put (Timing.work (d i)) ++ input i

theorem degree : Num (ports d input) d := by
  have hd : Word (ports d input) (fun i => Codec.nat.put (d i)) :=
    Word.input (ports d input) true
  exact hd.headField.congr fun i => by simpa only [List.append_nil] using field_zero (d i) []

theorem work : Num (ports d input) (fun i => Timing.work (d i)) := by
  have h : Word (ports d input) (fun i => Codec.nat.put (Timing.work (d i)) ++ input i) :=
    Word.input (ports d input) false
  exact h.headField.congr fun _ => field_zero _ _

theorem read : Word (ports d input) input := by
  have h : Word (ports d input) (fun i => Codec.nat.put (Timing.work (d i)) ++ input i) :=
    Word.input (ports d input) false
  exact (h.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _

theorem bound (i : α) (key : (ports d input).Key) :
    ((ports d input).val key i).length + 1 ≤ size (d i) (input i) := by
  change Bool at key
  cases key
  · change (Codec.nat.put (Timing.work (d i)) ++ input i).length + 1 ≤ _
    rw [List.length_append,Codec.nat_length,size]
    omega
  · change (Codec.nat.put (d i)).length + 1 ≤ _
    rw [Codec.nat_length,size]
    omega

private theorem available {k e : ℕ} (s : OrdinaryRAM.Context k e) (w : Bits) :
    Ports (8+(k+1)) (s.base.set (34+k) w) := by
  constructor
  · intro i hi
    rw [State.set_other _ (show i ≠ 34+k by omega)]
    exact s.ports.1 _ hi
  intro i hi
  rw [State.set_other _ (show i ≠ 34+k by omega)]
  exact s.ports.2 _ (by omega)

private theorem price (A C b e n : ℕ) (hn : 0 < n) :
    1 + A*n^b + C*n^e ≤ (1+A+C)*n^(max b e) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ hn)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))

set_option maxHeartbeats 680000 in
theorem compile (k : ℕ) (hd : ∀ i, 5 ≤ d i) (out : α → Bits)
    (h : Word (ports d input) out) :
    ∃ r : Code, ∀ i, r.Runs k (d i) (input i) (out i) := by
  obtain ⟨p,A,b,start⟩ := Layers.Source.prepend (k+1)
  let reg := fun key : Bool => if key then 26 else 0
  obtain ⟨q,_,⟨C,e,hC⟩,run⟩ := h.assign reg (dst := 0) (base := 35+k)
    (by intro key; unfold reg; split <;> omega) (by omega)
  refine ⟨⟨.seq p q,1+A+C,max b e⟩,?_⟩
  intro i w s
  let u := s.base.set (34+k) w
  let y : Layers.Source := ⟨d i,hd i,input i,[],[]⟩
  have hs := available s w
  have hdeg : u.reg 26 = Codec.nat.put (d i) := by
    unfold u
    rw [State.set_other _ (show 26 ≠ 34+k by omega)]
    exact s.degree
  have init := start y u hs hdeg
  let t := u.set 0 y.padded.v
  let n := size (d i) (input i)
  have hn : 0 < n := by unfold n size; omega
  have hval : ∀ key, t.reg (reg key) = (ports d input).val key i := by
    rintro (_|_)
    · exact State.set_here ..
    · change t.reg 26 = _
      unfold t
      rw [State.set_other _ (by decide : 26 ≠ 0)]
      exact hdeg
  have cap : ∀ key, ((ports d input).val key i).length ≤ n-1 := fun key =>
    Nat.le_sub_one_of_lt (bound d input i key)
  have raw := run t i (n-1) hval cap (by rw [show t.reg 0 = _ from hval false]; exact cap false)
    (fun j hj => by
      unfold t
      rw [State.set_other _ (show j ≠ 0 by omega)]
      exact hs.2 j (by omega))
  have step := raw.mono (hC _)
  unfold t at step
  rw [Nat.sub_add_cancel hn,State.set_set] at step
  apply (init.seq step).mono
  exact price A C b e n hn

end Code

end GI.Quartic.OrdinaryRAM.Regular.Comparison

