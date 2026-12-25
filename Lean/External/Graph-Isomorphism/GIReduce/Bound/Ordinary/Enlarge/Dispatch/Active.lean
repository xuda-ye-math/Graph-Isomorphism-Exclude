module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Scope
public import GIReduce.Bound.Height.Align.Solve

@[expose] public section

/-!
# Restoration calls after immediate top exits

Every remaining callback is a positive-mass ordinary task.
The reached test is decidable from the generator lists, so
none of the branch choices use a noncomputable task label.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (hd : 5 ≤ d) {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Resources a r c j)

abbrev Child := {q : s.Ticket w // ¬ q.frame.Reached hd}

noncomputable def activeChild (q : s.Ticket w) : Option (s.Child w hd) :=
  if h : q.frame.Reached hd then none else some ⟨q,h⟩

theorem child_positive (q : s.Child w hd) : 0 < q.val.frame.taskMass :=
  q.val.frame.unfinished_mass hd q.property

theorem early_rank {v : F.Stage false} (q : v.Child w hd)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    q.val.frame.taskLabel.rank < F.taskLabel.rank :=
  Tasks.Label.next_rank (x := F.taskLabel) (by intro he; cases he)
    (.first (child_step w q.val models estimates (v.child_positive w hd q)))

variable (recursiveCalls : ∀ q : s.Child w hd,
      Query (fun y : F.Request c => y.val.Reply) q.val.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

noncomputable def handle (q : s.Ticket w) :
    Query (fun y : F.Request c => y.val.Reply) q.Reply :=
  F.exitOrContinue q.frame hd r.operation (s.child_controls w q).1 (s.child_bits w ord U q)
    (fun h => recursiveCalls ⟨q,h⟩)

noncomputable def rowsQuery : Query (fun y : F.Request c => y.val.Reply) (Stage.Job.rows (s := s) w).Reply :=
  s.intersect w ord T U.toSupply (s.handle w ord hd U recursiveCalls)

noncomputable def attempts := s.descendants w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f

noncomputable def callbacks := (s.attempts w ord hd T U recursiveCalls f).filterMap (s.activeChild w hd)

theorem mem_callbacks (q : s.Child w hd) :
    q ∈ s.callbacks w ord hd T U recursiveCalls f ↔ q.val ∈ s.attempts w ord hd T U recursiveCalls f := by
  rw [callbacks,List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    unfold activeChild at he
    split at he
    · simp only [reduceCtorEq] at he
    exact (congrArg Subtype.val (Option.some.inj he)) ▸ hv
  exact fun h => ⟨q.val,h,by rw [activeChild,dite_eq_right q.property]⟩

theorem callback_count : (s.callbacks w ord hd T U recursiveCalls f).length ≤ 2 :=
  (List.length_filterMap_le _ _).trans
    (s.descendants_length w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f)

end GI.Faithful.Ordinary.Frame.Stage
