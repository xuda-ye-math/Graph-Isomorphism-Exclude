module

public import GIReduce.Bound.LogSquared.Active.Transcript
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitGeometry

@[expose] public section

/-!
# Row ownership on the marked domain, including the empty top block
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

open GI.Abelian.Preliminary GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Mark q z)

theorem view :
    (presentation q z r).view.ρ.toPerm = (Cover q z r).subtype :=
  RightAction.toPerm_ofPerm _

def layout : (presentation q z r).Layout where
  owner := Wreath.chartOwner F.degree (z.orbitLayer (q.task.gamma F)).count
    (Affine.Marker.width (q.task.gamma F) (base q z) r)
  slots := withEmpty.comp ((q.task.orbitRows F z).action.toPerm.comp (readTop q z r))
  equivariant g y := by
    obtain ⟨a,rfl⟩ := (shortMap q z r).rangeRestrict_surjective g
    rw [view,MonoidHom.comp_apply,MonoidHom.comp_apply,read_apply]
    exact Wreath.chartOwner_move
      ((q.task.top F).range.subtype ((q.task.orbitRows F z).outer a))
      (Affine.Marker.blocks (q.task.gamma F) (base q z) r (q.task.orbitProjection F) a) y
  trivial := by
    intro g hg
    change readTop q z r g = 1 at hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply,hg,map_one,map_one]
  fixed _ := rfl

theorem layout_bounded : (layout q z r).Bounded (degree q z r) F.degree :=
  (layout q z r).bounded _

theorem top_width : F.degree ≤ degree q z r := Nat.le_add_right _ _


end GI.LogSquared.Wide.Active
end
