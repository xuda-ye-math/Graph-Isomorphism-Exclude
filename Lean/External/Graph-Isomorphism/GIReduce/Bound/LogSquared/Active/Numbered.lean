module

public import GIReduce.Bound.LogSquared.Active.Edge

@[expose] public section

/-!
# The same orbit cover on a smaller permutation domain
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

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (r : Mark q z) (ht : F.Exact)

def shortMap := Affine.Marker.chart (q.task.gamma F) (base q z) r
  (q.task.orbitProjection F) (q.task.top F).range.subtype

theorem same_kernel : (shortMap q z r).ker = (q.task.orbitAction F z).ker :=
  Affine.Marker.chart_kernel _ _ _ _ _ (q.task.top F).range.subtype_injective

def numbering : q.task.OrbitCover F z →* Equiv.Perm (Fin (degree q z r)) :=
  chartDenote (shortMap q z r) (q.task.orbitAction F z) (same_kernel q z r).ge

theorem faithful : Function.Injective (numbering q z r) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine (chartDenote_ker (shortMap q z r) (q.task.orbitAction F z)
    (same_kernel q z r).ge).trans ?_
  rw [same_kernel,Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]

def input : GI.Faithful.Numbered d (degree q z r) (q.task.OrbitCover F z) where
  action := numbering q z r
  injective := faithful q z r
  gens := (q.task.orbitChartInput F z hn ht).gens
  generated := (q.task.orbitChartInput F z hn ht).generated
  classBound := q.task.orbitCover_class F z hn ht

theorem generators :
    (input q z hn r ht).gens.map (input q z hn r ht).action =
      (z.orbitGenerators (q.task.gamma F) (q.task.orbitProjection F)).map (shortMap q z r) := by
  change ((z.orbitGenerators (q.task.gamma F) (q.task.orbitProjection F)).map
    (q.task.orbitAction F z).rangeRestrict).map (numbering q z r) = _
  rw [List.map_map]
  exact List.map_congr_left fun a _ => chartDenote_apply (shortMap q z r)
    (q.task.orbitAction F z) (same_kernel q z r).ge a


end GI.LogSquared.Wide.Active
end
