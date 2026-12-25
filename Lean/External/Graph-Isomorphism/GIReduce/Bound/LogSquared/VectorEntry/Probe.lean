module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Size
public import GIReduce.Bound.LogSquared.VectorEntry.Cells

@[expose] public section

/-!
# Bounding the probe dimension at every depth by the initial measure
-/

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

omit [DecidableEq P] in
theorem dimension (main : GI.CFSG) (A : Relative N u w v) (path : Track.Reaches R e A.profile) :
    u ≤ size j e := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have hm := (full_mass main path).trans (Track.Child.power_bound e d j.measure h)
  have hs : A.profile.mass ≤ Cost.extent j e :=
    hm.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (by unfold Track.Child.sizePower; omega))
  exact (Mixed.Vector.bits_large (Fact.out : p.Prime).one_lt u).trans
    (hs.trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 39 ≠ 0) _)))

variable (main : GI.CFSG)
    (inc : (vectors R e).Inclusion X)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (size j e)) (src : GI.Vector.Source.Sourced N.action (size j e))
    (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (hl : (Track.family R e X).label z = A.profile.label)
    (many : 2 ≤ Fintype.card I) (o : I)

def probeFragment :
    Wide.Fragment go (A.Relations S o) (Relative.Relations.Good A S o) True
      (A.child S o).profile.mass 0 0 0 := by
  let B := A.child S o
  have step := A.child_probe_edge main.factors main.outer_estimates S o (a := Track.weight d e) many
  have hm : B.probeInput.profile.mass ≤ 2 * R.maxLog := (A.child_drop S o many).le.trans localMass
  let port := vectorPort inc z B.probeFrame B.probeInput
    (B.probe_bounds (A.blockFrame_bounds S o hn) (A.child_roots S o hn)
      ((Nat.div_le_self _ _).trans (dimension main A path))) (A.block_probe_sourced S o src)
    (A.child_probe_roots S o hn)
    (path.extend step) hm B.probePair (by rw [hl]; exact step.step)
  exact postprocess go port (A.probeRelations S o) (A.probeRelations_good S o)

end GI.LogSquared.Wide.VectorEntry
end
