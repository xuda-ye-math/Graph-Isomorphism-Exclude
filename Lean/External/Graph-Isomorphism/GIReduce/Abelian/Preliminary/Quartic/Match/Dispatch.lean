module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Lift
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Fragment

@[expose] public section

/-!
# A terminal comparison at an arbitrary focus width

The finite linkage test is charged on success and rejection. The
decoder is applied to the answer of the comparison alone. No child
address of the mixed recursion is allocated by this stage.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame

universe v z

variable {G Q H : Type} [Group G] [Group Q] {d m s k n a work calls : ℕ}
    {j : Internal d} {R : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    {B : Branch.{v,z,0}} {x : B.Node}
    (go : B.Calls (fun y : R.Request c => y.val.Reply) x)
    (D : Paired d m s k n G Q) (data : D.FocusOptions R c r p a)
    (T : Tables.Reduction r d) (left right : Perm n)
    (hd : 5 ≤ d) (ht : T.Correct) (hp : T.Priced)
    (hw : (Paired.work r p).eval (Scales.mk d).F j.measure ≤ work)
    (hn : (Input.linkedCalls r p).eval (Scales.mk d).P j.measure ≤ calls)

def dispatch (good : Answer H → Prop) (decode : Answer G → Answer H)
    (reject : D.test ≠ true → good none)
    (sound : ∀ b, values b = D.B.equalizer left right → good (decode b)) :
    Branch.Fragment go (Answer H) good True 0 0 work calls := by
  letI := D.faithful.decidableEq
  by_cases h : D.test = true
  · let body := D.focusDispatch T data h left right
    refine Branch.Fragment.terminal go (body.bind (fun b => .done (decode b))) ?_ ?_ ?_
    · intro f _ hf
      rw [Query.run_bind,Query.run]
      unfold ValidShort at hf
      rw [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact sound _ (D.focusDispatch_exact T data h left right f ht hp hf)
    · intro f _
      rw [Query.localCost_bind,Query.localCost,add_zero]
      exact (D.focusDispatch_priced T data h left right f hd hp).1.trans hw
    intro f _
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact (D.focusDispatch_priced T data h left right f hd hp).2.trans hn
  refine Branch.Fragment.terminal go (.charge (D.testFee r.operation) (.done none))
    (fun _ _ _ => reject h) ?_ (fun _ _ => Nat.zero_le _)
  intro f _
  rw [Query.localCost,Query.localCost,add_zero]
  apply le_trans _ hw
  apply (D.test_price r.operation hd data.width).trans
  exact (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))

end GI.Abelian.Preliminary.Match
