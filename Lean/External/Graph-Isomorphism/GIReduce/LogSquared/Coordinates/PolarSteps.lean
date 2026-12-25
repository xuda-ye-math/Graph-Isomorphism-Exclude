module

public import GIReduce.LogSquared.Coordinates.PolarFinish

@[expose] public section

/-! # The finite polar scan freezes its current list at the first missed row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical.Polar Module

namespace TensorIndex
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]

def polarStep (p : Bool × List V) (r : List (Module.End K V)) : Bool × List V :=
  if p.1 then p else
    match r.find? (hit p.2) with
    | none => (true,p.2)
    | some A => (false,p.2.map A)

theorem polarClosed (s : List V) (R : List (List (Module.End K V))) :
    R.foldl polarStep (true,s) = (true,s) := by
  induction R with
  | nil => rfl
  | cons r R ih => exact ih

theorem polarScan (s : List V) (R : List (List (Module.End K V))) :
    (R.foldl polarStep (false,s)).2 = scan R s := by
  induction R generalizing s with
  | nil => rfl
  | cons r R ih =>
    rw [List.foldl_cons,scan]
    simp only [polarStep,Bool.false_eq_true,↓reduceIte]
    split
    · next h => rw [polarClosed,h]
    · next h => rw [h]; exact ih _

def polarPrefix (s : List V) (R : List (List (Module.End K V))) (j : ℕ) :=
  (R.take j).foldl polarStep (false,s)

theorem polarNext (s : List V) (R : List (List (Module.End K V))) (j : Fin R.length) :
    polarPrefix s R (j.val+1) = polarStep (polarPrefix s R j.val) (R.get j) := by
  rw [polarPrefix,polarPrefix,List.take_succ_eq_append_getElem j.isLt,List.foldl_append]
  rfl

theorem polarSize (s : List V) (R : List (List (Module.End K V))) (j : ℕ) :
    (polarPrefix s R j).2.length = s.length := by
  rw [polarPrefix,polarScan,scan_length]

theorem polarEnd (s : List V) (R : List (List (Module.End K V))) :
    (polarPrefix s R R.length).2 = scan R s := by
  rw [polarPrefix,List.take_length,polarScan]

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
