module

public import GIReduce.Bound.LogSquared.Equations.Residual
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Equation

@[expose] public section

/-!
# A strict potential drop for active constituents on the raw section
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

include hi main ha in
theorem price (a : q.task.Label F) :
    potential (q.task.TypeGroup F a) + 1 ≤ F.taskPotential := by
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp (q.task.weight F ha a 1).1
  have hx := q.task.occurs F ha a q.inside i hi'
  have hs := q.task.witness_section F hi.1 hi.2 a i hx
  have hp := q.task.witness_drop F hi.1 hi.2 a i hx main.factors main.outer_estimates
  have hn := q.task.type_nontrivial F ha a
  have ht : 0 < height (F.Part i) := by
    have := height.positive (image a)
    omega
  have hm : GI.Height.mass (F.Upper i) ≤ GI.Height.mass (F.Part i) :=
    GI.Height.mass.image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  apply le_trans _ (F.part_potential i)
  exact le_sub_iff_add_le.mp (potential.unit hn (hp.trans_lt (Nat.sub_lt ht Nat.one_pos))
    ((GI.Height.mass.of_section hs).trans hm))

include hi main in
theorem edges (hs : Mixed.Source y.frame F) (he : F.Exact) :
    q.task.LinearEdges F q.inside ha (Track.weight d e) y.frame :=
  q.task.principal_edges F q.inside ha hs he
    (q.task.principal_steps F ha y.frame (fun a => (price q ha hi main a).trans hs.potential))


end GI.LogSquared.Wide.Active
end
