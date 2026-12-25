module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Action

@[expose] public section

/-!
# Exactly which cases remain at an ordinary node

All upper and early positive restorations use direct recursive
children. The two late and two active cases retain their original
types, intervals and individual fourth-power allowances.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}
universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x) {work calls : ℕ}


abbrev Piece (work calls : ℕ) (p : F.Open ht hd k) :=
  Branch.Fragment go p.Reply p.Good p.Inside p.allowance p.equations work calls

structure OrdinaryPorts (B : Branch.{n,i,0}) (x : B.Node)
    (F : Frame u) (ht : F.Exact) (hd : 5 ≤ d) where
  send : ∀ t : F.Transfer ht hd, B.Port x t.Reply t.job.Good t.frame.taskMass

structure RemainingCases (F : Frame u) (ht : F.Exact) (hd : 5 ≤ d)
    (k work calls : ℕ) where
  late : ∀ y, Piece go work calls (Open.late (F := F) (ht := ht) (hd := hd) (k := k) y)
  lateCopy : ∀ z y, Piece go work calls
    (Open.lateCopy (F := F) (ht := ht) (hd := hd) (k := k) z y)
  active : ∀ e, Piece go work calls (Open.active (F := F) (ht := ht) (hd := hd) (k := k) e)
  activeCopy : ∀ z e, Piece go work calls
    (Open.activeCopy (F := F) (ht := ht) (hd := hd) (k := k) z e)

variable {go}

def RemainingCases.resolve (L : RemainingCases go F ht hd k work calls)
    (H : OrdinaryPorts B x F ht hd) :
    ∀ p : F.Open ht hd k, Piece go work calls p
  | .ordinary t => (H.send t).fragment go True 0 work calls
  | .late y => L.late y
  | .lateCopy z y => L.lateCopy z y
  | .active e => L.active e
  | .activeCopy z e => L.activeCopy z e

end GI.Faithful.Ordinary.Frame
