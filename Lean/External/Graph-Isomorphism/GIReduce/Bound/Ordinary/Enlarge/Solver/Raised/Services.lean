module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Price

@[expose] public section

/-!
# An ordinary action that allows accumulated current-top growth

The original scope receives the focused matching questions and
all elementary top questions. Its index allowance remains active
even when the current frame has acquired a nontrivial top.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

namespace Plan

variable (t : Plan)


open GI.Faithful.Inflated

structure Services (hd : 5 ≤ d) (k : ℕ) where
  order : ExceptionalOrder.{0} d t.a
  models : GI.CFSG.Factors
  estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor
  tables : Tables.Reduction t.rates d
  correct : tables.Correct
  priced : tables.Priced
  affine : AffineSolver d k
  bounded : affine.Priced t.b
  top : ∀ {j u : Internal d} (R : Frame j) (F : Frame u),
    R.Exact → F.Exact → R.Raised F (copySize.substitute t.domain) t.depth →
    TopService R F t.rules hd k (t.other.prices.work.eval (Scales.mk d).F j.measure)
      (t.other.prices.calls.eval (Scales.mk d).P j.measure)

namespace Services

universe n i

variable {k : ℕ} {t} {hd : 5 ≤ d} (S : t.Services hd k)

def kit (j : Internal d) : Kit t.a t.rates t.domain t.depth t.rules j :=
  ⟨S.order,S.models,S.tables,S.correct,S.priced,t.grant j⟩

variable {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request t.rules => z.val.Reply) x}
    {ht : F.Exact}

abbrev Residual (go : B.Calls (fun z : R.Request t.rules => z.val.Reply) x)
    (F : Frame u) (ht : F.Exact) (hd : 5 ≤ d) (k : ℕ) :=
  RemainingCases go F ht hd k (t.other.prices.work.eval (Scales.mk d).F j.measure)
    (t.other.prices.calls.eval (Scales.mk d).P j.measure)

def ordinary (hr : R.Exact) (h : R.Raised F t.domain t.depth)
    (H : OrdinaryPorts B x F ht hd) (L : Residual go F ht hd k)
    (hl : B.label x = F.taskLabel) (hm : B.mass x = F.taskMass)
    (he : u.Reply = B.Reply x) (hg : ∀ y, u.Good y → B.Good x (cast he y)) :
    Branch.Action go (t.rules.prices.work.eval (Scales.mk d).F j.measure)
      (t.rules.prices.calls.eval (Scales.mk d).P j.measure) :=
  let T := S.top R F hr ht (h.after F.selfScope)
  let V := fun z => S.top R (F.originalFrame z) hr (F.original_top ht z) (h.after (F.copyScope z))
  let D := (S.kit j).pick h H L T V
  let fee := t.fee.eval (Scales.mk d).F u.measure
  (action S.affine S.bounded fee D hl hm he hg).widen go
    (t.work F j hd h.measure) (t.calls F j h.measure)

end Services

end Plan

end Raised

end GI.Faithful.Ordinary.Frame
