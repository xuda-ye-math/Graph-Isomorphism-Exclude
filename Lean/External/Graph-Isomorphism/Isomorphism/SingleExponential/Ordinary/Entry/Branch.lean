module

public import Isomorphism.SingleExponential.Ordinary.Entry.Gate
public import Isomorphism.SingleExponential.Ordinary.Entry.Visit
public import Isomorphism.First.Quartic.First.Linear.Engine.Program
public import Isomorphism.Quartic.Model.Entry.Replay

@[expose] public section

/-!
# The two branches of the physical frame pass

The probe runs with the transcript preserved in the first free
register. A short reply is used directly. In the empty case the
absence of a coset propagates down every layer.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large
open GI.Quartic.Large.Linear.Engine (Traversal)
open GI.Quartic.Large.Linear.Engine.Adapter (FrameInput Return)
open GI.Quartic.Large.Linear (Visit Answers)
open GI.Quartic.Large.Replay (start)

abbrev Family (p : Rules) := ∀ d, ∀ hd : 5 ≤ d, Continuation p d hd

/-- The mixed program receives a transcript only if the prescribed
kernel is still unfinished. Its reserve is the original frame reserve. -/
structure MixedMachine (k : ℕ) {p : Rules} (A : Family p) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (he : F.Exact),
    Entry F → j.Compact → ∀ (hn : ¬ F.Reached hd) (f : GI.Quartic.Large.Linear.Answers F p),
    (∀ z : F.Request p, z.val.Good (f z)) →
    ∀ v out, Visit f v out (start F) (A d hd j F he hn) →
    ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 v) (s.set 0 out) (C*(2+d+reserve j+v.length)^b)

variable {k d : ℕ} (W : Traversal) {j : Internal d} {F : Frame j}
    (hd : 5 ≤ d) (hE : Entry F) (s : State) (hs : Ports (6+k) s)
    (hd' : s.reg 26 = Codec.nat.put d)

include hE hs hd'

theorem probe_run (v : Bits) :
    let t := s.set (Linear.slot k) v
    RunsTo (probe W k).code (t.set 0 (shortWord F)) (t.set 0 (mark F hd))
      ((probe W k).A*(2+d+reserve j+(shortWord F).length)^(probe W k).b) :=
  (probe W k).single (⟨⟨d,hd,j⟩,F,hE⟩ : FrameInput) _ (work_le j) _ (Linear.saved hs v)
    (by rw [State.set_other _ (by unfold Linear.slot; omega : 26 ≠ Linear.slot k),hd'])

theorem restore_run (y : (F.question hd).pureTop.Reply) (hy : (F.question hd).pureTop.Good y) :
    let r := (F.question hd).pureTop.wireReply y
    RunsTo (.branch (.top 1) (restore W k).code Linear.negative)
      ((s.set 0 (shortWord F)).set 1 r)
      (s.set 0 (j.encodeReply (F.process hd 0 y).1))
      (2*(shortWord F).length+6+
        (restore W k).A*(2+d+reserve j+(shortWord F).length+r.length)^(restore W k).b) := by
  cases y with
  | none =>
    rw [Linear.process_empty]
    apply (RunsTo.choose_no (by rfl) (Linear.negative_run hs (shortWord F))).mono
    omega
  | some a =>
    let i : Return := ⟨⟨⟨d,hd,j⟩,F,hE⟩,⟨some a,hy⟩⟩
    apply (RunsTo.choose_yes (by rfl) ((restore W k).run i _ (work_le j) s hs hd')).mono
    exact Nat.add_le_add_right (by omega) _

omit hE hs hd'

variable {p : Rules} {A : Family p} (R : MixedMachine k A)

def program := Linear.dispatch k (probe W k).code (restore W k).code R.code

def coefficient := 100+3*(probe W k).A+(restore W k).A+R.C

def exponent := 1+(probe W k).b+(restore W k).b+R.b

theorem price {t u w : ℕ} (ht : 1 ≤ t) (hu : u ≤ t) (hw : w ≤ t) :
    100*t+3*((probe W k).A*u^(probe W k).b)+(restore W k).A*w^(restore W k).b+R.C*t^R.b ≤
      coefficient W R * t^exponent W R := by
  rw [coefficient,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3]
  unfold exponent
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right ht (by omega))))
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right ht (by omega)))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega))

end GI.SingleExponential.Frames
