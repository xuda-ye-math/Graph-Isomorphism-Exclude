module

public import Isomorphism.First.Quartic.Ordinary.Regular.Controller
public import Isomorphism.First.Quartic.Ordinary.Residual.Mixed
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Controller

@[expose] public section

/-!
# Wire formats for the nine cases of the raised kit

The same four continuations are used for one copy and two copies.
In particular the structural dialogue submits an upper question on
the *actual* direct or paired frame. No duplicated frame is sent as a
recursive call in its own right.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Payload (α : Type) where
  input : Bits
  reply : α → Bits

structure Format where
  rows : ∀ {d : ℕ} {v : Internal d} {F : Frame v} {b : Bool}
    (_measure : ℕ) (s : F.Stage b) (w : GeneratorCoset (v.cover.group × v.cover.group)),
    Payload (Stage.Job.rows (s := s) w).Reply
  affine : ∀ {d k : ℕ} {hd : 5 ≤ d} {v : Internal d} {F : Frame v}
    (_measure : ℕ) (q : Elementary.Call F hd k), Payload q.Reply

variable {d k : ℕ} {hd : 5 ≤ d} {u : Internal d} {F : Frame u} {ht : F.Exact}

def upper (measure : ℕ) (G : Frame u) : Payload u.Reply :=
  ⟨Codec.nat.put measure ++ packet G,u.encodeReply⟩

def lateArm : F.LateJob ht hd k → Arm
  | .layer .upper => .upper
  | .layer (.paired _ _) => .upper
  | .layer (.rows _) => .late
  | .affine _ => .active

def arm : F.Remaining ht hd k → Arm
  | .direct q => lateArm q
  | .rows _ => .early
  | .double _ q => lateArm q

variable (E : Format) (measure : ℕ)

def Format.late : ∀ q : F.LateJob ht hd k, Payload q.Reply
  | .layer .upper => upper measure F.direct
  | .layer (.paired w y) => upper measure (F.paired ((F.lateStage ht).pack w y))
  | .layer (.rows w) => E.rows measure (F.lateStage ht) w
  | .affine q => E.affine measure q

def Format.word : ∀ q : F.Remaining ht hd k, Payload q.Reply
  | .direct q => E.late measure q
  | .rows w => E.rows measure (F.earlyStage ht) w
  | .double _ q => E.late measure q

def Format.input (q : F.Remaining ht hd k) := (arm q).wrap (E.word measure q).input

def Format.output (f : F.Services ht hd k) (q : F.Remaining ht hd k) :=
  (E.word measure q).reply (f q)

end GI.Quartic.OrdinaryRAM.Regular

