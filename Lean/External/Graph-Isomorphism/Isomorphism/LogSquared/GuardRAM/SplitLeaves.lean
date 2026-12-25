module

public import GIReduce.Bound.LogSquared.VectorEntry.Cells
public import Isomorphism.LogSquared.GuardRAM.Safe

@[expose] public section

/-! # Point support survives both the row calls and the relation probe -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable {I : Type} [Fintype I] [DecidableEq I]
open GI.Faithful.Ordinary.Frame.Quartic

variable (main : GI.CFSG)
    (inc : (vectors R e).Inclusion X)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (size j e)) (src : GI.Vector.Source.Sourced N.action (size j e))
    (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (hl : (Track.family R e X).label z = A.profile.label)
    (many : 2 ≤ Fintype.card I) (o : I)


variable {H : X.Job → Prop} {aux : (fullAttachments R e).Inclusion X}
    (ok : Permits H inc aux) (hp : N.points.Nodup) (f : Inputs R c l t)

include ok hp in
theorem safe_probe :
    Safe X H z ((probeFragment main inc A S hn src path localMass z go hl many o).visits f) := by
  intro q hq
  simp only [probeFragment,postprocess,List.mem_singleton] at hq
  subst q
  exact ok.vector _ hp

include ok hp in
theorem safe_cell (y : N.VectorPair) (a b : I) :
    Safe X H z ((cellFragment inc main.factors main.outer_estimates A S hn src path localMass
      z go hl y many a b).visits f) := by
  dsimp only [cellFragment]
  split
  · exact safe_nil H
  intro q hq
  simp only [postprocess,List.mem_singleton] at hq
  subst q
  exact ok.vector _ hp

end GI.LogSquared.Wide.VectorEntry
end
