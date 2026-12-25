module

public import GIReduce.Bound.LogSquared.Active.Budget

@[expose] public section

/-!
# A numbered preliminary request carrying its own path
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Vector.Affine
structure Packet (R : Frame j) (e : ℕ) (hd : 5 ≤ d) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  extent : job.measure ≤ Cost.extent j e ^ 10
  item : Affine.Raw.Item frame hd
  inside : item.Inside (frame.partSlice (some false)) frame.leftover
  live : ¬ item.task.topOnly frame
  seed : item.task.leaf.job.Seed
  nonprincipal : ¬ Principal item.task.leaf.frame.action item.task.leaf.job.f
  mark : Mark item seed
  request : Question item seed mark
  small : Fits item seed mark request
  path : Track.Reaches R e (child item seed mark)

namespace Packet
variable (v : Packet R e hd)

abbrev Reply := v.request.Reply

def Valid := Good v.item v.seed v.nonprincipal v.mark v.request

def mass := v.item.task.orbitMass v.frame v.seed

theorem positive : (1:ℝ) ≤ v.mass := by
  exact_mod_cast v.item.task.orbitMass_pos v.frame v.seed v.nonprincipal v.live

def numbered : GI.Faithful.Numbered d (degree v.item v.seed v.mark)
    (Cover v.item v.seed v.mark) where
  action := (shortMap v.item v.seed v.mark).range.subtype
  injective := (shortMap v.item v.seed v.mark).range.subtype_injective
  gens := (v.seed.orbitGenerators (v.item.task.gamma v.frame)
    (v.item.task.orbitProjection v.frame)).map (shortMap v.item v.seed v.mark).rangeRestrict
  generated := by
    rw [listGroup_map,v.seed.orbitGenerators_eq,Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (shortMap v.item v.seed v.mark).rangeRestrict_surjective
  classBound := GammaHat.of_injective (interpret v.item v.seed v.nonprincipal v.mark)
    (interpret_bijective v.item v.seed v.nonprincipal v.mark).1
    (v.item.task.orbitStructure_class v.frame v.seed v.nonprincipal v.exact)

end Packet

def packets (R : Frame j) (e : ℕ) (hd : 5 ≤ d) : Tariff.Auxiliary where
  Job := Packet R e hd
  Reply := Packet.Reply
  Good := Packet.Valid
  label v := (child v.item v.seed v.mark).label
  mass v := v.mass
  positive := Packet.positive


end GI.LogSquared.Wide.Active
end
