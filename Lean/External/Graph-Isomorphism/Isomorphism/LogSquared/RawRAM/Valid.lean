module

public import Isomorphism.LogSquared.RawRAM.Session

@[expose] public section

/-! # Only the physical calls of reached leaves are required -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

def Handles (E : Rule) (v : Site) (extra : Bits) (q : Leaf v) (a : q.Reply)
    (s : Script) : Prop :=
  ∀ (pre rem : Script) (tail : Bits), pre ++ rem = s → (rem ≠ [] → tail = []) →
    E (arguments (fields v extra) (wire q.frame q.job) (tape pre ++ tail))
      (event (Driver.frame (reply q.frame a) ++ tail) rem)

variable {E : Rule} (v : Site) (f : Replies v.x.F v.x.hd)
    (s : Item v.x.F v.x.hd → Script) (extra : Bits)

def Ready (E : Rule) : Prop :=
  ∀ q ∈ visited v f, q.Good (service v f q) ∧
    (q.frame.points = v.e.frame.points → Handles E v extra q (service v f q) (path v s q))

theorem valid (pre rem : Script) (tail : Bits) (h : Ready v f s extra E)
    (split : pre ++ rem = log v f s) (stop : rem ≠ [] → tail = []) :
    (session v f s extra pre rem tail).Valid probe probeCost E := by
  refine ⟨fun q hq => (h q hq).1,?_,split,stop,rfl⟩
  intro q hq pts l r t eq done
  have hl := (h q hq).2 pts l r t eq done
  cases r with
  | nil => rw [Driver.frame_word] at hl; exact hl
  | cons => exact hl

theorem split_tape {l : Script} {w y : Bits} {b : Bool} (h : Served l w b y) :
    ∃ pre rem tail, pre ++ rem = l ∧ (rem ≠ [] → tail = []) ∧
      w = tape pre ++ tail ∧
      ∀ out, report out b y = event (Driver.frame out ++ tail) rem := by
  have h' : Served (l.map id) w b y := by simpa only [List.map_id] using h
  simpa only [List.map_id] using Served.decode h'

end GI.LogSquared.Feedback.RawPlay
end
