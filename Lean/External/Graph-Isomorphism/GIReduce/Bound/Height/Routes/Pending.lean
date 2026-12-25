module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Routes.Transfer
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Edge

@[expose] public section

/-!
# Jobs left after routing the ordinary quotients and early rows

The unresolved services are ordinary recursion, the late alternating
row problem and the elementary module problem. A late service can
operate on the original frame or the two-copy frame. The latter is
recorded explicitly to preserve the original cost and rank comparison.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Simple GI.Faithful.Linked GI.Faithful.Ordinary.Elementary

variable {d a k : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)

theorem Transfer.edge {F ht hd} (t : Transfer (j := j) F ht hd)
    (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) : F.OrdinaryEdge t.frame a := by
  cases t with
  | upper H e hc hn => exact e.ordinary a hc (H.unfinished_mass hd hn)
  | restore w q => exact Stage.early_edge w ord hd models q estimates

inductive Pending (k : ℕ) where
  | ordinary (t : F.Transfer ht hd)
  | late (w : GeneratorCoset (j.cover.group × j.cover.group))
  | affine (q : Call F hd k)
  | lateCopy (z : GeneratorCoset F.Fiber)
      (w : GeneratorCoset ((F.originalPair z).cover.group × (F.originalPair z).cover.group))
  | affineCopy (z : GeneratorCoset F.Fiber) (q : Call (F.originalFrame z) hd k)

namespace Pending

variable {F ht hd}

abbrev Reply : F.Pending ht hd k → Type
  | .ordinary t => t.Reply
  | .late w => Answer ((F.lateStage ht).G w × (F.lateStage ht).G w)
  | .affine q => q.Reply
  | .lateCopy z w =>
    let s := (F.originalFrame z).lateStage (F.original_top ht z)
    Answer (s.G w × s.G w)
  | .affineCopy _ q => q.Reply

def Good : (q : F.Pending ht hd k) → q.Reply → Prop
  | .ordinary t,r => t.job.Good r
  | .late w,r => values r = (F.lateStage ht).goal w
  | .affine q,r => q.Good r
  | .lateCopy z w,r => values r = ((F.originalFrame z).lateStage (F.original_top ht z)).goal w
  | .affineCopy _ q,r => q.Good r

def allowance : F.Pending ht hd k → ℕ
  | .ordinary t => t.frame.taskMass
  | .late _ => 2*(20480*F.activeMass true)
  | .lateCopy z _ => 2*(20480*(F.originalFrame z).activeMass true)
  | _ => 0

def equations : F.Pending ht hd k → ℕ
  | .affine q => Nat.clog 2 q.order
  | .affineCopy _ q => Nat.clog 2 q.order
  | _ => 0

end Pending

abbrev ShortProgram (c : Rules) := Query (fun y : F.Request c => y.val.Reply)

abbrev ShortAnswers (c : Rules) := ∀ y : F.Request c, y.val.Reply

abbrev Recalls (k : ℕ) (c : Rules) := ∀ p : F.Pending ht hd k, F.ShortProgram c p.Reply

end GI.Faithful.Ordinary.Frame
