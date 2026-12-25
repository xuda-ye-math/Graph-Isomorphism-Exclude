module

public import GIReduce.Abelian.Types.Ordinary.Question
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Controller

@[expose] public section

/-!
# Mixed addresses for a reached principal equation

The recursive child retains the actual question and the old frame
scope. Its reachability certificate starts from the ordinary parent,
also when a temporary duplicate presents the equation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.LinearSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}
    {v : Internal d} {P : Ordinary.Frame v} {a b : ℕ}

structure PayloadOver (R : Ordinary.Frame j) (p : Monomial) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (D : ∀ {w : Internal d} {H : Ordinary.Frame w}, H.Equation hd k → Type) where
  base : Internal d
  frame : Ordinary.Frame base
  exact : frame.Exact
  scope : R.Raised frame p e
  equation : frame.Equation hd k
  inside : equation.Inside
  question : D equation

abbrev Payload (R : Ordinary.Frame j) (p : Monomial) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  PayloadOver R p e hd k Question

structure Tracked (R : Ordinary.Frame j) (p : Monomial) (e b : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  data : Payload R p e hd k
  reached : Mixed.Reached R b data.question.state

def tracked (R : Ordinary.Frame j) (p : Monomial) (e b : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    Tariff.Auxiliary where
  Job := Tracked R p e b hd k
  Reply z := z.data.question.Reply
  Good z := z.data.question.Good
  label z := z.data.question.state.label
  mass z := z.data.question.price
  positive z := z.data.question.positive

universe n i

variable {B : GI.Tasks.Branch.{n,i,0}} {z : B.Node}
    (L : (tracked R p e b hd k).Ports B z)
    (r : Mixed.Reached R b (Mixed.ordinary P))
    (hz : B.label z = P.taskLabel)
    (he : F.Exact) (scope : R.Raised F p e)
    (x : F.Equation hd k)

abbrev Edges := x.source.request.task.LinearEdges F x.source.inside x.live (Mixed.factor d b) P

def port (inside : x.Inside) (h : Edges (b := b) (P := P) x) (w : Question x) :
    B.Port z w.Reply w.Good w.price :=
  let task : Payload R p e hd k := ⟨u,F,he,scope,x,inside,w⟩
  let child : Tracked R p e b hd k := ⟨task,.extend r (w.edge h)⟩
  L child w.price le_rfl (hz.symm ▸ (w.edge h).step)

def trackedPorts (h : x.Inside → Edges (b := b) (P := P) x) : x.LinearPorts B z :=
  fun inside =>
    { compare a s t := port L r hz he scope x inside (h inside) (.compare a s t)
      probe a := port L r hz he scope x inside (h inside) (.probe a)
      preliminary a y hy := port L r hz he scope x inside (h inside) (.preliminary a y hy) }

end GI.Faithful.Ordinary.Elementary.LinearSolver
