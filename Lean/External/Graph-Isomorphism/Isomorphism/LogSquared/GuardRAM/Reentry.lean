module

public import GIReduce.Bound.LogSquared.Stages.Return
public import Isomorphism.LogSquared.GuardRAM.Mask

@[expose] public section

/-! # A zero-mass job has no recursive child -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

open GI.Tables
variable (X : Tariff.Auxiliary.{i}) (node : Track.Ticket R e ⊕ X.Job)
def Clear (l : List ((Track.family R e X).Child node)) : Prop :=
  ∀ w ∈ l, Sum.elim (fun y : Track.Ticket R e => GI.RAM.FrameTable.Pointwise y.frame)
    (fun _ => True) ((Track.family R e X).next node w)

def Only (l : List ((Track.family R e X).Child node)) : Prop :=
  ∀ w ∈ l, Sum.elim (fun y : Track.Ticket R e => GI.RAM.FrameTable.Pointwise y.frame)
    (fun _ => False) ((Track.family R e X).next node w)

theorem nil_only : Only X node [] := fun _ hw => (List.not_mem_nil hw).elim

namespace Return
variable {v : Internal d} {H : Frame v}
    (main : GI.CFSG) (h : Track.Reaches R e (ordinary H)) (hc : v.Compact)

variable (r : Reserve R e c u)
variable {node : Track.Ticket R e ⊕ X.Job} {s : Mixed.State}
    (go : Respond R e X c w u node) (reach : Track.Reaches R e s)
    (hl : (Track.family R e X).label node = s.label)
    (he : H.Exact) (edge : Mixed.Edge d (Track.weight d e) s (ordinary H))


theorem descent (hd : 5 ≤ d) (a : ℕ) (f : Inputs R c w u)
    (ok : GI.RAM.FrameTable.Pointwise H ∨ H.taskMass = 0) :
    Only X node ((descend main hc r go reach hl he edge hd a).visits f) := by
  unfold descend
  dsimp only [Fragment.price]
  unfold Zero.choose
  split
  · exact nil_only _ _
  · rename_i hn
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ok.resolve_right hn

end Return
end GI.LogSquared.Wide.Stages
end
