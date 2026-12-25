module

public import GIReduce.Bound.Height.Equations.Top
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Replay

@[expose] public section

/-!
# Executing the elementary top or active split in an ancestor scope

A top question uses ordinary short requests in its local frame. Its
bridge leaves those questions unchanged when presenting them to the
ancestor. An active question records exactly one callback and sends
that callback directly to the ancestor interface.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.EquationTop

open GI.Bound GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j i : Internal d} {F : Frame j} {R : Frame i} {hd : 5 ≤ d}
    {q C : Rules} {u v : Monomial}
    (T : F.EquationTop hd k q u v) (B : R.Bridge F C q)
    (g : ∀ e : F.Equation hd k, R.ShortProgram C e.Reply)
    (x : Call F hd k)

def piece : (w : Branch x.request.task F) → B.Replay (Ans := Equation.Reply) g w.Reply
  | .top t => B.short g (T.run x t)
  | .active z ha => B.call g ⟨x,ha,z⟩

def split := T.piece B g x x.request.branch

variable (f : R.ShortAnswers C)

theorem piece_valid (w : Branch x.request.task F)
    (hf : ValidShort f (T.piece B g x w).body)
    (hg : ∀ e ∈ (T.piece B g x w).visits f, ValidShort f (g e) → e.Good ((g e).run f)) :
    w.Good ((T.piece B g x w).body.run f) := by
  cases w with
  | top t =>
    change t.job.Good ((B.lift (T.run x t)).run f)
    rw [B.run]
    exact T.valid x t _ (B.valid f (T.run x t) hf)
  | active z ha => exact hg ⟨x,ha,z⟩ List.mem_cons_self hf

theorem split_valid (hf : ValidShort f (T.split B g x).body)
    (hg : ∀ e ∈ (T.split B g x).visits f, ValidShort f (g e) → e.Good ((g e).run f)) :
    x.Good ((T.split B g x).body.run f) :=
  T.piece_valid B g x f x.request.branch hf hg

theorem piece_inside (w : Branch x.request.task F) (e : F.Equation hd k)
    (h : e ∈ (T.piece B g x w).visits f) : e.source = x := by
  cases w with
  | top t => contradiction
  | active z ha =>
    change e ∈ [⟨x,ha,z⟩] at h
    exact congrArg Equation.source (List.mem_singleton.mp h)

theorem split_inside (hx : x.Inside (F.partSlice (some false)) F.leftover)
    (e : F.Equation hd k) (h : e ∈ (T.split B g x).visits f) : e.Inside := by
  rw [Equation.Inside,T.piece_inside B g x f x.request.branch e h]
  exact hx

theorem split_count : ((T.split B g x).visits f).length ≤ 1 := by
  unfold split
  cases x.request.branch
  · exact Nat.zero_le _
  exact le_rfl

theorem split_mass :
    (((T.split B g x).visits f).map Equation.mass).sum ≤ Nat.clog 2 x.order := by
  unfold split
  cases x.request.branch
  · exact Nat.zero_le _
  exact le_rfl

end GI.Faithful.Ordinary.Frame.EquationTop
