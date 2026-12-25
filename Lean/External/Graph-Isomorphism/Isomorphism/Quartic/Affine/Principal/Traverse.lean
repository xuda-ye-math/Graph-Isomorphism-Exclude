module

public import Isomorphism.Quartic.Affine.Principal.Dispatch
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Iterate
public import GIMachine.Quartic.Affine.Principal.Capacity

@[expose] public section

/-!
# Compiling one complete centralizer traversal

The counter is twice the squared dimension. On the initial input its
value is read by elimination, even if the coordinate lists are
redundant. The tape bound is used only to price the RAM loop.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


namespace Collect

open GI.Vector.Affine.Frame Control

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def result (z : Leaf i) := outcome z.u
  (assemble z.hs z.hn (H z.d) (z.d+2+Nat.clog 2 z.N)).result

theorem tape_step (z : Leaf i) (j : ℕ) :
    Control.either (forward H i) (backward i a) z.d z.cap
      (tape z H j) (tape z H (j+1)) := by
  unfold tape
  rw [Function.iterate_succ_apply']
  exact dispatch_step H z _

theorem final_tape (z : Leaf i) :
    tape z H (2*z.M.dimension^2) = backWord [false] z.input (result H z) := by
  unfold tape
  rw [complete]
  rfl

variable {α : Type} {Γ : Context α} (z : α → Leaf i)

private theorem tail {b : Bool} {x : α → Bits}
    (h : Word Γ (fun j => b :: x j)) : Word Γ x :=
  (h.drop (Num.const Γ 1)).congr fun _ => rfl

theorem start (h : Word Γ (fun j => (z j).input)) :
    Word Γ (fun j => tape (z j) H 0) := by
  have hd := (Problem.read (fun j => (z j).toProblem) h).2
  have hg : Word Γ (fun j => gens (z j).u (z j).M.initial) := by
    apply Word.congr (hd.perms.compressed hd.degree)
    intro j
    exact congrArg (Codec.permutation (z j).m).list.put
      (Atom.Grow.reduce_map (z j).M.domain (z j).u (z j).view.faithful (z j).M.gens).symm
  exact (Word.bit Γ true).append (port_word (Word.bit Γ false) hg h)

theorem rounds (h : Word Γ (fun j => tape (z j) H 0)) :
    Num Γ (fun j => 2*(z j).M.dimension^2) := by
  have hs : Word Γ (fun j => port [false] (gens (z j).u (z j).M.initial) (z j).input) :=
    tail (b := true) h
  have hd := (Problem.read (fun j => (z j).toProblem) (read_port hs).2.2).2
  exact (Num.const Γ 2).mul (Cap.fixed_power hd.dimension 2)

theorem read_result (h : Word Γ (fun j => tape (z j) H (2*(z j).M.dimension^2))) :
    Word Γ (fun j => result H (z j)) := by
  have ht := h.congr fun j => final_tape H (z j)
  have hs : Word Γ (fun j => port [false] (result H (z j)) (z j).input) :=
    tail (b := false) ht
  exact (read_port hs).2.1

theorem traverse (adv : Advances i H) (join : Assembles)
    (e : ℕ) (small : ∀ (t : Leaf i) j, j ≤ 2*t.M.dimension^2 →
      (tape t H j).length ≤ t.cap^e) :
    Routine (fun t : Leaf i => t.d) (fun t => t.cap)
      (fun t => t.input) (result H) := by
  intro β f k
  let w := fun j l => tape (f j) H l
  have h₀ := start H f (Restrict.input _)
  have hn := rounds H f (Restrict.input _)
  have machine : Runs (Control.either (forward H i) (backward i a)) :=
    Runs.branch (forward_runs H adv join) (backward_runs join)
  have body := machine (fun z : β × ℕ => (f z.1).d) (fun z => (f z.1).cap)
    (fun z => w z.1 z.2) (fun z => w z.1 (z.2+1))
    (fun z => tape_step H (f z.1) z.2) (k+1)
  have loop := Flow.iterateCap (w := w) (d := fun j => (f j).d) (C := fun j => (f j).cap)
    e hn (fun j => small (f j)) body
  exact ((Flow.word h₀).seq loop).seq (Flow.word (read_result H f (Restrict.input _)))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
