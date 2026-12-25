module

public import Isomorphism.LogSquared.RawRAM.Source

@[expose] public section

/-! # Passing leaf correctness through the reindexed queue -/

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

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

def site (u : StageInput) (q : Item u.F u.hd) : Site :=
  ⟨u,q.lower,q.upper,q.inside,q.task.entry⟩

def Accepts (E : Rule) (extra : Bits) (u : StageInput) (q : Item u.F u.hd)
    (a : q.Reply) (s : Script) : Prop :=
  q.Good a ∧ (q.task.leaf.frame.points = q.task.entry.frame.points →
    Handles E (site u q) extra q.task.leaf a s)

variable {E : Rule} (r : Section) (z : r.x.sample.t.Pairs)
    (p : GeneratorCoset ((r.x.j.single r.x.hd).Source × (r.x.j.single r.x.hd).Source))
    (agree : (r.x.j.single r.x.hd).agrees r.U p) (f : Replies r.x.F r.x.hd)
    (s : Item r.x.F r.x.hd → Script)

theorem ready {extra : Bits} (h : z.answer = some p)
    (ok : ∀ q ∈ (send r z).requests f, Accepts E extra r.x q (f q) (s q)) :
    Ready (r.site p agree) f s extra E := by
  intro q hq
  apply ok (item (r.site p agree) q)
  erw [visits r z p agree f h]
  exact List.mem_map_of_mem hq

theorem script_eq (h : z.answer = some p) :
    log (r.site p agree) f s = ((send r z).requests f).flatMap s := by
  erw [visits r z p agree f h,List.flatMap_map]
  rfl

end GI.LogSquared.Feedback.RawPlay
end
