module

public import Isomorphism.LogSquared.RawRAM.Fields

@[expose] public section

/-! # Substituting a physical script at each reached affine leaf -/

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



abbrev probe : Family 0 := fun d _ => GI.Faithful.Inflated.Two.solver d
theorem probeCost : Budgeted probe 8 := fun d _ => GI.Faithful.Inflated.Two.priced d le_rfl

variable (v : Site)

abbrev Leaf := GI.Vector.Affine.Large.Leaf v.e.frame 0 (v.x.j.single v.x.hd).measure

def item (q : Leaf v) : Item v.x.F v.x.hd :=
  ⟨v.B,v.U,v.inside,⟨v.e,q⟩⟩

abbrev plan := v.e.plan (probe v.x.d v.x.hd) (probeCost v.x.d v.x.hd)

variable (f : Replies v.x.F v.x.hd) (s : Item v.x.F v.x.hd → Script)

abbrev service (q : Leaf v) := f (item v q)
abbrev path (q : Leaf v) := s (item v q)
def visited := (plan v).tree.requests (service v f)
def log := (visited v f).flatMap (path v s)
def value := (plan v).tree.run (service v f)
def answer := reply v.e.frame (value v f).data

def session (extra : Bits) (pre rem : Script) (tail : Bits) : Stream.{0} 0 where
  r := start v extra (tape pre ++ tail)
  Q := Bits × Bits
  ask := Prod.fst
  ack z := Driver.frame z.2
  f := service v f
  path := path v s
  pre := pre
  rem := rem
  tail := tail

theorem result (extra : Bits) (pre rem : Script) (tail : Bits) :
    (session v f s extra pre rem tail).result probe probeCost =
      event (Driver.frame (answer v f) ++ tail) rem := by
  cases rem with
  | nil => rw [Driver.frame_word]; rfl
  | cons => rfl

end GI.LogSquared.Feedback.RawPlay
end
