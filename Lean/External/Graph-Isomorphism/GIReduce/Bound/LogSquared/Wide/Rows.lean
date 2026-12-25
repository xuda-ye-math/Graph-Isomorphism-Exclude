module

public import GIReduce.Bound.LogSquared.Marks.Mass
public import GIReduce.Bound.LogSquared.Wide.CompareCost

@[expose] public section

/-!
# First-stage requests on the restricted alphabet

The comparison and both enlarged requests use the same shortened
display. Their joint answer is expressed in the original groups.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (go : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
open GI.Faithful.Ordinary.Frame.Mixed
variable {v : Internal d} {R : Frame v} {e p h : ℕ}
    (s : R.Stage false) (z : GeneratorCoset (v.cover.group × v.cover.group))

namespace Rows

abbrev left := Marks.side false (s.source z) (s.left z)
abbrev right := Marks.side false (s.source z) (s.right z)
abbrev shift := (Marks.projection false (s.source z)).points (s.offset z).val
abbrev Ticket := (left s z).Ticket (right s z)

theorem edge (main : GI.CFSG) (he : ShortClass.degreePower+1 ≤ e)
    (q : Ticket s z) (hm : 0 < q.frame.taskMass) :
    Edge d (Track.weight d e) (ordinary R) (ordinary q.frame) :=
  Marks.early main (s.source z) (s.contains z) (s.left_aligned z) he (s.right_aligned z) q hm

variable {s z go}
def fragment (main : GI.CFSG)
    (P : Comparison (left s z) (right s z) (shift s z) F c w u p h)
    (L : ∀ q : Ticket s z, Restore go (left s z) (right s z) work calls q)
    (fee : ℕ) :
    Fragment go (Answer (s.G z × s.G z)) (fun y => values y = s.goal z)
      True (2*(20480*R.activeMass false)) 0 (4*fee + p + 2*work) (h + 2*calls) := by
  rw [← Marks.goal false s z]
  exact P.fragment L fee (Marks.early_mass main (s.source z) (s.contains z))

end Rows
end GI.LogSquared.Wide
end
