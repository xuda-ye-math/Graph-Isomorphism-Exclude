module

public import GIReduce.Bound.Height.Align.Parts
public import GIReduce.Bound.Height.Pair.KernelTop

@[expose] public section

/-!
# The three possible requests in a single layer

The two upper jobs carry the frame on the original top. The middle
job retains the actual rows and their offset. A response is raw data.
Correctness is required only at requests that were actually visited.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.top.ker = F.kernel)

noncomputable def earlyStage (ht : F.top.ker = F.kernel) : F.Stage false where
  slice := F.partSlice (some false)
  exactTop := ht
  thin := F.partSlice_le _
  part := le_rfl

noncomputable def lateStage (ht : F.top.ker = F.kernel) : F.Stage true where
  slice := F.witnessSlice
  exactTop := ht
  thin := le_rfl
  part := F.partSlice_le _

theorem early_remainder : (F.earlyStage ht).Remainder (Slice.start j.base) :=
  (F.marked_perfect false).symm

theorem late_remainder : (F.lateStage ht).Remainder F.leftover :=
  F.marked_late.symm

namespace Stage

variable {F} {b : Bool} (s : F.Stage b)

abbrev upper := s.slice.upperRequest s.full

def directFrame (h : F.Bundled s.slice) : Frame s.upper := F.upperFrame _ h

theorem direct_top (h : F.Bundled s.slice) :
    (s.directFrame h).top.ker = (s.directFrame h).kernel :=
  F.upper_top_kernel _ h s.exactTop.ge

theorem upper_none (R : Slice j.base) (hr : s.Remainder R)
    (h : s.upper.Good none) :
    (∅ : Set (j.cover.group × j.cover.group)) =
      pairedSet R.pairMap j.left.solutions j.right.solutions := by
  have he : (∅ : Set j.cover.group) =
      s.slice.pairMap ⁻¹' ((s.slice.pairMap '' j.left.solutions) ∩
        (s.slice.pairMap '' j.right.solutions)) := s.slice.upper_exact s.full none h
  apply Eq.symm
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have hx := ((s.remainder_iff R hr _).mp ((R.agree_pair _ _).mp hp.2.2)).1
  have hy := (s.slice.agree_pair _ _).mpr hx
  have hm : p.1 ∈ s.slice.pairMap ⁻¹' ((s.slice.pairMap '' j.left.solutions) ∩
      (s.slice.pairMap '' j.right.solutions)) :=
    ⟨⟨p.1,hp.1,rfl⟩,⟨p.2,hp.2.1,hy.symm⟩⟩
  exact (show p.1 ∈ (∅ : Set j.cover.group) from he.symm ▸ hm)

variable (w : GeneratorCoset (j.cover.group × j.cover.group))
    (z : GeneratorCoset (s.G w × s.G w))

def doubleFrame (h : F.Bundled s.slice) : Frame (s.secondRequest w z) :=
  F.pairedFrame _ h (s.pack w z)

theorem double_top (h : F.Bundled s.slice) :
    (s.doubleFrame w z h).top.ker = (s.doubleFrame w z h).kernel :=
  F.paired_top_kernel _ h (s.pack w z) s.exactTop.ge

inductive Job where
  | upper
  | rows (w : GeneratorCoset (j.cover.group × j.cover.group))
  | paired (w : GeneratorCoset (j.cover.group × j.cover.group))
      (z : GeneratorCoset (s.G w × s.G w))

namespace Job

variable {s}

abbrev Reply : s.Job → Type
  | .upper => s.upper.Reply
  | .rows w => Answer (s.G w × s.G w)
  | .paired w z => (s.secondRequest w z).Reply

def Good : (q : s.Job) → q.Reply → Prop
  | .upper, r => s.upper.Good r
  | .rows w, r => values r = s.goal w
  | .paired w z, r => (s.secondRequest w z).Good r

def upperCount : s.Job → ℕ
  | .upper => 1
  | .rows _ => 0
  | .paired _ _ => 1

def rowCount : s.Job → ℕ
  | .rows _ => 1
  | _ => 0

end Job
end Stage
end GI.Faithful.Ordinary.Frame
