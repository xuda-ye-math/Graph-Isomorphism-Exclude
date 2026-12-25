module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Extended
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Replay inside a suspended ordinary caller

The outer saved register is moved to a single framed prefix of the loop
input and restored on exit. Every intermediate request is unchanged, so
the existing loop uses the saved register internally. The two moves have
cost linear in the caller's saved word, irrespective of the result size.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

namespace Suspended

def pack (x : Source) (w : Bits) : Source :=
  {x with v := record w x.v, answer := record w x.answer}

def ready (ok : Source → Prop) (y : Source) : Prop :=
  ∃ x w, ok x ∧ y = pack x w

theorem next {ok : Source → Prop} (h : NextWide ok) : NextWide (ready ok) := by
  intro α Γ y pre rem hy hs hd hf hw hv ht
  unfold ready at hy
  choose x w hx he using hy
  have heq : y = fun i => pack (x i) (w i) := funext he
  subst y
  have hrec : Word Γ (fun i => Driver.frame (w i) ++ (x i).v) :=
    hv.drop (Num.const Γ 1)
  obtain ⟨save,body⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split hrec
  have e := h (x := x) pre rem hx hs hd hf hw body ht
  have answer := ((Word.const Γ [false,true]).append
    (GI.RAM.Quartic.Aligned.Common.Fields.frame_word save)).append
      (e.drop (Num.const Γ 1))
  apply (e.iteTop e answer).congr
  intro i
  cases rem i with
  | nil => exact List.append_assoc _ _ _
  | cons => rfl

variable {m d : ℕ}

def start (m : ℕ) := Driver.save (34+m) 0 1

def finish (m : ℕ) := Program.seq (.op (.pop 0)) (Driver.restore (34+m) 0 1)

theorem start_run (v w : Bits) :
    Batch (start m) (held (k := m) (d := d) v w) (slot (record w v))
      (17*w.length+9) := by
  intro a
  have h := Driver.save_exec (held (k := m) (d := d) v w a)
    (show 34+m ≠ 0 by omega) (show 34+m ≠ 1 by omega) (by decide) w
    (by rw [held_eq,State.set_here])
    (by rw [held,State.set_other _ (show 1 ≠ 0 by decide),
      State.set_other _ (show 1 ≠ 34+m by omega),a.ports.1 1 (by decide)])
  rw [held_eq,State.set_set,State.set_eq _ (slot_free v a _ le_rfl)] at h
  rw [State.set_other _ (show 0 ≠ 34+m by omega),slot,State.set_here,State.set_set] at h
  rw [held_eq]
  exact h.within

theorem finish_run (v w : Bits) :
    Batch (finish m) (slot (k := m) (d := d) (record w v)) (held v w)
      (16*w.length+9) := by
  intro a
  have p := Executes.op (slot (record w v) a) (.pop 0)
  rw [Op.apply,Op.cost,slot,State.set_here,record,List.tail_cons,State.set_set] at p
  have h := Driver.restore_exec (slot (Driver.frame w ++ v) a)
    (show 34+m ≠ 0 by omega) (show 34+m ≠ 1 by omega) (by decide) w v
    (slot_free _ _ _ le_rfl) (by simp [slot,a.ports.1 1 (by decide)]) (State.set_here ..)
  rw [slot,State.swap_set _ (show 0 ≠ 34+m by omega),State.set_set] at h
  rw [show 16*w.length+9 = 1+1+(16*w.length+7) by omega]
  exact (p.seq h).within

def routine (m : ℕ) (r : Routine) : Routine where
  code := .seq (.basic (start m)) (.seq r.code (.basic (finish m)))
  A := 53+r.A*2^r.b
  b := max 1 r.b

theorem bound (m : ℕ) (r : Routine) (x : Source) (w : Bits) {n : ℕ}
    (hn : n ≤ r.fee (pack x w).wideSize) :
    1+(17*w.length+9)+(1+n+(16*w.length+9)) ≤ (routine m r).fee (x.wideSize+w.length) := by
  let t := x.wideSize+w.length
  have ht : 0 < t := by unfold t wideSize; omega
  have hp : (pack x w).wideSize ≤ 2*t := by
    simp only [pack,t,wideSize,record_length]
    omega
  have he := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp r.b))
  rw [Nat.mul_pow,← Nat.mul_assoc] at he
  change _ ≤ (53+r.A*2^r.b)*t^(max 1 r.b)
  rw [Nat.add_mul]
  have h₁ := Nat.pow_le_pow_right ht (le_max_left 1 r.b)
  rw [pow_one] at h₁
  have h₂ := he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (le_max_right 1 r.b)))
  have hw : w.length ≤ t := Nat.le_add_left _ _
  omega

end Suspended

theorem NextWide.compileHeld {ok : Source → Prop} (next : NextWide ok) (m : ℕ) :
    ∃ r : Routine, ∀ x : Source, ok x → ∀ {X : Type*} (l : List X) (u v : X → Bits),
      l.map (fun q => (u q,v q)) = x.log → ∀ w : Bits, ∃ n,
        Eval (schedule m x.d u v) r.code (held x.v w) (held x.answer w) l n ∧
        n ≤ r.fee (x.wideSize+w.length) := by
  obtain ⟨r,run⟩ := NextWide.compile (Suspended.next next) m
  refine ⟨Suspended.routine m r,?_⟩
  intro x hx X l u v hl w
  let C := schedule m x.d u v
  obtain ⟨n,body,hn⟩ := run (Suspended.pack x w) ⟨x,w,hx,rfl⟩ l u v hl
  have enter := Eval.basic (C := C) (Suspended.start_run x.v w)
    (fun a => slot_free _ a _ (show 34+m ≤ 35+m by omega))
  have exit := Eval.basic (C := C) (Suspended.finish_run x.answer w) (held_clean rfl _ _)
  have done := enter.seq (body.seq exit)
  rw [List.nil_append,List.append_nil] at done
  exact ⟨_,done,Suspended.bound m r x w hn⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
