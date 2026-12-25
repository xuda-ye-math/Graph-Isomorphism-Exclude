module

public import GIReduce.Vector.Affine.Descent.Envelope

@[expose] public section

/-!
# Recursive quotient and residual transport

A decision consists of a proper invariant cut or a proof of simplicity.
The two children are executed sequentially. Each call retains the sum
of the dimensions actually handed to the simple-module routine and
the charges of the two local procedures.
-/

namespace GI.Vector.Affine

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

abbrev Decision (N : Frame.{0,0} p P d) := N.Cut ⊕ PLift N.action.Simple

structure Procedures (d k : ℕ) where
  select {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension) : Decision N × ℕ
  simple {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (x : Job N) (h : N.Envelope k s)
    (hn : 0 < N.dimension) (hs : N.action.Simple) : x.Reply × ℕ

structure Execution (x : Job N) where
  reply : x.Reply
  nodes : ℕ
  leaves : ℕ
  dimensions : ℕ
  charge : ℕ

namespace Procedures

variable (D : Procedures d k)

def run {N : Frame.{0,0} p P d} (x : Job N) (h : N.Envelope k s) (hn : 0 < N.dimension) : Execution x :=
  let z := D.select N h hn
  match z.1 with
  | .inr hi =>
    let y := D.simple x h hn hi.down
    ⟨y.1,1,1,N.dimension,z.2 + y.2⟩
  | .inl C =>
    let u := run (x.quotient C) (h.upper C) C.upper_pos
    match hu : u.reply.answer with
    | none =>
      let he : (x.quotient C).solutions = ∅ := by
        rw [← u.reply.correct,hu]
        rfl
      ⟨x.noQuotient C he,1+u.nodes,u.leaves,u.dimensions,z.2 + u.charge⟩
    | some b =>
      let hb : b.solutions = (x.quotient C).solutions := by
        rw [← u.reply.correct,hu]
        rfl
      let l := run (x.residual C b hb) (h.lower C b.generators (u.reply.short b hu)) C.lower_pos
      ⟨x.restore C b hb l.reply,1+u.nodes+l.nodes,u.leaves+l.leaves,
        u.dimensions+l.dimensions,z.2+u.charge+l.charge⟩
termination_by N.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

alias exportedRunInduct := run.induct
end Procedures
end GI.Vector.Affine
