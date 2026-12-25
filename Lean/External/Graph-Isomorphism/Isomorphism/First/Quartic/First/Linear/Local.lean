module

public import Isomorphism.First.Quartic.First.Linear.Dispatch
public import Isomorphism.First.Quartic.First.Linear.Branches

@[expose] public section

/-!
# Local computations remaining after the linear dispatch

The probe sees the static word. The positive return sees just the word
and one nonempty certified reply. Only the residual routine receives
a variable transcript, and only on obstructed frames which fail the
size test. All three bounds use their own local operation counts.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary Replay

abbrev Family (c : Rules) := ∀ d, ∀ hd : 5 ≤ d, Ordinary.Exact.Residual c d hd

abbrev Domain := ∀ {d : ℕ} {j : Internal d}, Frame j → Prop

structure Probe (k : ℕ) (c : Rules) (e : ℕ) (E : Domain) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j), F.Exact → E F → j.Compact →
    ∀ s : State, Ports (6+(k+1)) s → s.reg 26 = Codec.nat.put d →
      RunsTo code (s.set 0 (shortWord F)) (s.set 0 (output F hd c e))
        (A*(2+d+fee F hd e+(shortWord F).length)^b)

structure Positive (k : ℕ) (c : Rules) (e : ℕ) (E : Domain) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j), F.Exact → E F → j.Compact →
    (j.tryLinear hd e).1 = none → F.Fits hd c →
    ∀ y : (F.question hd).pureTop.Reply, y ≠ none → (F.question hd).pureTop.Good y →
    ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put d →
      let r := (F.question hd).pureTop.wireReply y
      RunsTo code ((s.set 0 (shortWord F)).set 1 r)
        (s.set 0 (j.encodeReply (F.process hd e y).1))
        (A*(2+d+(F.process hd e y).2+(shortWord F).length+r.length)^b)

structure Residual (k : ℕ) {c : Rules} (S : Family c) (E : Domain) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (he : F.Exact),
    E F → j.Compact → ∀ (h : F.Hard hd c) (f : Answers F c), (∀ z : F.Request c, z.val.Good (f z)) →
    let q := (S d hd).expand j F he h
    ∀ v out, Visit f v out (start F) q →
    ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put d →
      RunsTo code (s.set 0 v) (s.set 0 out) (A*(2+d+q.localCost f+v.length)^b)

variable {k e d : ℕ} {c : Rules} {S : Family c} {E : Domain} {j : Internal d} {F : Frame j}

theorem Positive.branch (a : Positive k c e E) (hd : 5 ≤ d) (he : F.Exact) (hE : E F) (hc : j.Compact)
    (h : (j.tryLinear hd e).1 = none) (ha : F.Fits hd c)
    (y : (F.question hd).pureTop.Reply) (hy : (F.question hd).pureTop.Good y)
    (s : State) (hs : Ports (6+k) s) (hd' : s.reg 26 = Codec.nat.put d) :
    let r := (F.question hd).pureTop.wireReply y
    RunsTo (.branch (.top 1) a.code negative) ((s.set 0 (shortWord F)).set 1 r)
      (s.set 0 (j.encodeReply (F.process hd e y).1))
      (2*(shortWord F).length+6+
        a.A*(2+d+(F.process hd e y).2+(shortWord F).length+r.length)^a.b) := by
  cases y with
  | none =>
    rw [process_empty]
    apply (RunsTo.choose_no (by rfl) (negative_run hs (shortWord F))).mono
    omega
  | some u =>
    apply (RunsTo.choose_yes (by rfl) (a.run d hd j F he hE hc h ha (some u)
      (by simp) hy s hs hd')).mono
    omega

theorem Probe.at_history (p : Probe k c e E) (hd : 5 ≤ d) (he : F.Exact) (hE : E F) (hc : j.Compact)
    (s : State) (hs : Ports (6+k) s) (hd' : s.reg 26 = Codec.nat.put d) (v : Bits) :
    let t := s.set (slot k) v
    RunsTo p.code (t.set 0 (shortWord F)) (t.set 0 (output F hd c e))
      (p.A*(2+d+fee F hd e+(shortWord F).length)^p.b) :=
  p.run d hd j F he hE hc _ (saved hs v)
    (by rw [State.set_other _ (by unfold slot; omega : 26 ≠ slot k),hd'])

def coefficient (p : Probe k c e E) (a : Positive k c e E) (r : Residual k S E) :=
  100+3*p.A+a.A+r.A

def exponent (p : Probe k c e E) (a : Positive k c e E) (r : Residual k S E) :=
  1+p.b+a.b+r.b

theorem price (p : Probe k c e E) (a : Positive k c e E) (r : Residual k S E)
    {t u w z : ℕ} (ht : 1 ≤ t) (hu : u ≤ t) (hw : w ≤ t) (hz : z ≤ t) :
    100*t+3*(p.A*u^p.b)+a.A*w^a.b+r.A*z^r.b ≤
      coefficient p a r * t^exponent p a r := by
  rw [coefficient,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3]
  unfold exponent
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      · apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right ht (by omega))
    · apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right ht (by omega))
  · apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right ht (by omega))

end GI.Quartic.Large.Linear
