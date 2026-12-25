module

public import Isomorphism.First.Caller.Active.Base
public import Isomorphism.First.Caller.Affine.Rebase
public import GIMachine.First.Adjusted.Scope

@[expose] public section

/-!
# Returning a conjunction to the original request port

The upper solver works on an accounting presentation with a prefix
of identity generators. Removing that prefix preserves the compressed
initial operand and every subsequent intersection, including the
ordered log of raw requests.
-/

namespace GI.Quartic.Table.Intersections

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d k : ℕ} {r : Rates} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst}

def includeTask (q : w.FirstTask h hf r) :
    r.Request (base w h hf) (w.firstTable h hf) :=
  ⟨q.val,q.property.trans (r.auxiliary.mono_size _ (Nat.add_le_add_right
    (Nat.clog_mono_right 2 (Fixed.Power.original _ _ 13)) _))⟩

variable (g : Replies w h hf r)

def replies : w.FirstReplies h hf r := fun q => g (includeTask q)

theorem relay (b : Block) (s u : State) (qs : List (w.FirstTask h hf r)) (n : ℕ)
    (run : LocalRun (Resolve.rawPort k w h hf (replies g)) b s u qs n) :
    LocalRun (port k w h hf g) b s u (qs.map includeTask) n :=
  by
    refine Primitive.relabel includeTask ?_ run
    intro q v t hq
    rcases hq with ⟨a,b,c⟩
    exact ⟨a,b,c⟩

variable (hd : 5 ≤ d)
    (hg : ∀ q : r.Request (base w h hf) (w.firstTable h hf),
      q.val.Good w.p (g q))

def ambient : Active.Base where
  G := w.baseGroup
  d := d
  hd := (by decide : 1 ≤ 5).trans hd
  p := w.p
  R := base w h hf
  W := w.firstBase h hf
  same := rfl
  padding := ⟨_,rfl⟩
  r := r
  t := w.firstTable h hf
  f := g
  valid := hg
  N := d + d * w.p + 1
  room := le_rfl

include hg in
theorem good (q : w.FirstTask h hf r) : q.val.Good w.p (replies g q) :=
  hg (includeTask q)

include hd hg in
theorem meet (a b : Answer w.baseGroup) :
    let A := Pair.meet (w.firstBase h hf) (by omega) r (w.firstTable h hf) a b
    let B := Pair.meet (base w h hf) (by omega) r
      (w.firstTable h hf) a b
    A.run (replies g) = B.run g ∧ (A.requests (replies g)).map includeTask = B.requests g := by
  cases a <;> cases b <;> simp only [Pair.meet,Query.run,Query.requests,List.map_nil,
    true_and]
  rename_i a b
  let wq := Pair.request ((by decide : 1 ≤ 5).trans hd) a b
  let q : w.FirstTask h hf r := ⟨wq.overBase, wq.allowed _ _⟩
  let q' : r.Request (base w h hf) (w.firstTable h hf) := ⟨wq.overBase, wq.allowed _ _⟩
  dsimp only [Pair.send,Query.run,Pair.read,Query.requests,List.map_cons,List.map_nil]
  refine ⟨?_,congrArg (fun z => [z]) (show includeTask q = q' from Subtype.ext rfl)⟩
  have same : g (includeTask q) = g q' :=
    rfl
  unfold replies
  rw [same]
  exact ((ambient g hd hg).shrink_eq _).symm

include hd hg in
theorem conjunction (l : List (Answer w.baseGroup)) :
    let A := Listed.conjunction (w.firstBase h hf) r (w.firstTable h hf) (by omega) l
    let B := Listed.conjunction (base w h hf) r
      (w.firstTable h hf) (by omega) l
    A.run (replies g) = B.run g ∧ (A.requests (replies g)).map includeTask = B.requests g := by
  induction l with
  | nil => exact ⟨(ambient g hd hg).initial.symm,rfl⟩
  | cons a l ih =>
    dsimp only [Listed.conjunction]
    rw [Query.run_bind,Query.run_bind,Query.requests_bind,Query.requests_bind,List.map_append,
      ih.1,ih.2]
    have e := meet g hd hg a (Listed.conjunction (base w h hf) r
      (w.firstTable h hf) (by omega) l |>.run g)
    exact ⟨e.1,congrArg (_ ++ ·) e.2⟩

end GI.Quartic.Table.Intersections
