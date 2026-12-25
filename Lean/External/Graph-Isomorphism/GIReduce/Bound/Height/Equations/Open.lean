module

public import GIReduce.Bound.Height.Equations.Price

@[expose] public section

/-!
# Remaining jobs after the elementary top split

Only active equations leave the elementary service. Their ambient
frames stay attached to each job, including when the late dialogue
runs on a two-copy presentation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Linked

variable {d k : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)

inductive Open (k : ℕ) where
  | ordinary (t : F.Transfer ht hd)
  | late (w : GeneratorCoset (j.cover.group × j.cover.group))
  | lateCopy (z : GeneratorCoset F.Fiber)
      (w : GeneratorCoset ((F.originalPair z).cover.group × (F.originalPair z).cover.group))
  | active (e : F.Equation hd k)
  | activeCopy (z : GeneratorCoset F.Fiber) (e : (F.originalFrame z).Equation hd k)

namespace Open

variable {F ht hd}

abbrev Reply : F.Open ht hd k → Type
  | .ordinary t => t.Reply
  | .late w => Answer ((F.lateStage ht).G w × (F.lateStage ht).G w)
  | .lateCopy z w =>
    let s := (F.originalFrame z).lateStage (F.original_top ht z)
    Answer (s.G w × s.G w)
  | .active e => e.Reply
  | .activeCopy _ e => e.Reply

def Good : (q : F.Open ht hd k) → q.Reply → Prop
  | .ordinary t,r => t.job.Good r
  | .late w,r => values r = (F.lateStage ht).goal w
  | .lateCopy z w,r => values r = ((F.originalFrame z).lateStage (F.original_top ht z)).goal w
  | .active e,r => e.Good r
  | .activeCopy _ e,r => e.Good r

def allowance : F.Open ht hd k → ℕ
  | .ordinary t => t.frame.taskMass
  | .late _ => 2*(20480*F.activeMass true)
  | .lateCopy z _ => 2*(20480*(F.originalFrame z).activeMass true)
  | _ => 0

def equations : F.Open ht hd k → ℕ
  | .active e => e.mass
  | .activeCopy _ e => e.mass
  | _ => 0

def Inside : F.Open ht hd k → Prop
  | .active e => e.Inside
  | .activeCopy _ e => e.Inside
  | _ => True

end Open

end GI.Faithful.Ordinary.Frame
