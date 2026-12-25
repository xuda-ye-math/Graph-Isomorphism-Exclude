module

public import GIMachine.Quartic.Affine.Descent.Problem
public import GIMachine.First.Quartic.LabelStack.Batch

@[expose] public section

/-!
# Local instructions of the affine interpreter

Each initial instruction selects a cut or solves a simple job. The
continuation after an upper call tests for absence before any residual
job is issued. The lower continuation only shifts its reply.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

abbrev System := ℕ → ℕ → Step Empty

universe v

def rule {ι : Type v} (d c : ι → ℕ) (x : ι → Bits) (a : ι → Jump) : System :=
  fun e n w j _ => ∃ t, e = d t ∧ n = c t ∧ w = x t ∧ j = a t

def prepare {ι : Type v} (d c : ι → ℕ) (x y : ι → Bits) (A : System) : System :=
  fun e n w j l => ∃ t, e = d t ∧ n = c t ∧ w = x t ∧ A e n (y t) j l

def arrange {ι : Type v} (x y : ι → Bits) (A : System) : System :=
  fun e n w j l => ∃ t, w = x t ∧ A e n (y t) j l

def either (yes no : System) : System := fun d c => branch (yes d c) (no d c)

def fresh (x : Bits) := false :: x

def flag (u v : Bits) := v.headD false :: pair u v.tail

structure Return where
  tag : Bool
  saved : Bits
  answer : Bits

namespace Return

variable (z : Return)

def input := (pair (z.tag :: z.saved) z.answer).tail

def output := z.tag :: pair z.saved z.answer

theorem restore : true :: z.input = pair (z.tag :: z.saved) z.answer := by
  rw [input,pair,frame,List.length_cons]
  rfl

end Return

variable {i : ℕ} (D : ∀ d, Procedures d i)

namespace Positive

def staged (z : Positive i) := flag z.input (z.selection D)

end Positive

def solveLeaf : System :=
  rule (fun z : Leaf i => z.d) (fun z => z.cap) (fun z => pair z.input [])
    (fun z => .done (z.result D))

structure Upper (i : ℕ) where
  z : Positive i
  C : z.M.Cut

namespace Upper

variable (w : Upper i)

def payload := pair w.z.input (w.z.rowsOf w.C)
def saved := false :: w.payload
def task := w.z.quotient w.C
def action := Jump.call w.saved (fresh w.task.input)

def beginCall (i : ℕ) : System :=
  rule (fun w : Upper i => w.z.d) (fun w => w.z.cap) payload action

end Upper

def beginCall := prepare (fun z : Positive i => z.d) (fun z => z.cap)
  (fun z => z.input) (Positive.staged D) (either (Upper.beginCall i) (solveLeaf D))

structure Residual (i : ℕ) extends Upper i where
  b : GeneratorCoset z.M.G
  hb : b.solutions = (z.x.quotient C).solutions
  hl : b.generators.length ≤ Nat.card z.P * Nat.card z.P

namespace Residual

variable (w : Residual i)

def answer := (Payload.cosetCodec w.z.m).put (w.b.project w.z.u)
def input := pair w.payload w.answer
def carry := Codec.nat.put w.z.m ++ (Codec.permutation w.z.m).put (w.z.u w.b.rep)
def saved := true :: w.carry
def task := w.z.residual w.C w.b w.hb w.hl
def action := Jump.call w.saved (fresh w.task.input)

def beginCall (i : ℕ) : System :=
  rule (fun w : Residual i => w.z.d) (fun w => w.z.cap) input action

end Residual

structure Restore (i : ℕ) where
  w : Residual i
  value : w.task.x.Reply

namespace Restore

variable (r : Restore i)

def answer := Solvable.reply r.w.task.u r.value.answer

def input := pair r.w.carry r.answer

def result := Solvable.reply r.w.z.u (r.w.z.x.restore r.w.C r.w.b r.w.hb r.value).answer

def finish (i : ℕ) : System :=
  rule (fun r : Restore i => r.w.z.d) (fun r => r.w.z.cap) input (fun r => .done r.result)

end Restore

def failed : System := fun _ _ _ j _ => j = .done [false]

def resumed (i : ℕ) : System := arrange (fun z : Bits × Bits => pair z.1 z.2)
  (fun z => flag z.1 z.2) (either (Residual.beginCall i) failed)

def returned (i : ℕ) : System := arrange Return.input Return.output
  (either (Restore.finish i) (resumed i))

def program := either (returned i) (beginCall D)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
