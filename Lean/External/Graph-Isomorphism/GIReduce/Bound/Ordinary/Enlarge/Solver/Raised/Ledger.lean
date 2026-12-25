module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Cost

@[expose] public section

/-!
# Classifying and charging the two recovery calls

The list bound concerns arbitrary answers. The fourth power is
applied after summing the two ordinary mass entries, so the
individual recoveries need no separate global factor.
-/

noncomputable section

namespace GI.Tasks.Branch

theorem ordinary_flat {I J : Type*} (l : List I) (children : I → List J)
    (m : I → ℕ) (cost : J → ℝ)
    (h : ∀ i, ((children i).map cost).sum ≤ (m i:ℝ)^4) :
    ((l.flatMap children).map cost).sum ≤ ((l.map m).sum:ℝ)^4 := by
  have hs := fourth_sum l (fun i => (m i:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  rw [Nat.cast_list_sum,List.map_map]
  apply le_trans _ hs
  clear hs
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact add_le_add (h i) ih

end GI.Tasks.Branch

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable {b : Bool} (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))
    {m n : ℕ}

namespace Comparison

variable {s w go} (P : Comparison s w R c m n)
    (L : ∀ q : s.Ticket w, Request go s w work calls q)
    (fee : ℕ) (f : R.ShortAnswers c)


theorem program_fourth (models : GI.CFSG.Factors) :
    ((P.visits L fee f).map (fun z => B.mass (B.next x z)^4)).sum ≤
      ((2*(20480*F.activeMass b):ℕ):ℝ)^4 := by
  apply le_trans (Branch.ordinary_flat (P.log L fee f) _ (fun q => q.frame.taskMass)
    _ (fun q => ?_))
  · apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr ((s.source w).trace_mass b (s.contains w)
      (fun i => (s.source w).classified_size models b i (s.contains w)) _ (P.length L fee f))
  simpa only [Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero] using
    (L q).fourth f True.intro

def fragment (models : GI.CFSG.Factors) :
    Branch.Fragment go (Stage.Job.rows (s := s) w).Reply
      (Stage.Job.rows (s := s) w).Good True (2*(20480*F.activeMass b)) 0
      (4*fee + m + 2*work) (n + 2*calls) where
  body := P.program L fee
  visits := P.visits L fee
  valid f _ := P.correct L fee f
  localCost f _ := P.program_work L fee f
  requests f _ := P.program_calls L fee f
  fourth f _ := le_add_of_le_of_nonneg (P.program_fourth L fee f models) (by positivity)

end Comparison

end Raised

end GI.Faithful.Ordinary.Frame
