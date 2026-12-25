module

public import Isomorphism.LogSquared.FrameRAM.TrailStart
public import Isomorphism.LogSquared.FrameRAM.Column
public import Isomorphism.LogSquared.FrameRAM.TrailEdge

@[expose] public section

/-! # Only the actual coordinate restrictions are admissible -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open GI.Service
namespace Trail

variable {r a : Node}

def residual (j : Trail r a) (c : GeneratorCoset a.H)
    (K : Subgroup (a.ambient c)) (s : Seeds K) : Trail r (a.tailNode c K s) :=
  ⟨j.prime,j.degree,j.limits,j.site,j.vec,j.dual,j.points,j.vec_site,j.dual_site,
    j.vec_mem,j.dual_mem,j.weight,j.pad,j.injective,j.take,fun g => j.covered g.val.val,j.round,
    j.clip,j.quiet,j.fixes,j.vector,j.form⟩

/-- The history is a proposition. The machine reads the root chart and the
mask alone. This invariant lets the caller transport *all* of its charts,
including the matrix actions, through a chain of batch restrictions. -/
inductive Lineage (r : Node) : {v : Node} → Trail r v → Prop
  | first : Lineage r (start r)
  | restrict {v : Node} {j : Trail r v} (h : Lineage r j) (c : GeneratorCoset v.H) :
      Lineage r (j.current c)
  | replay {v : Node} {j : Trail r v} (h : Lineage r j) (pos : 0 < v.B.n) :
      Lineage r (j.replay pos)
  | child {b : Sheet} {j : Trail r b.node} (h : Lineage r j)
      {x : b.Mark} (c : Sheet.Descent x) (p : b.node.Model)
      (thin : (c.child p).Thin) :
      Lineage r (j.trans (edge c p))
  | tail {v : Node} {j : Trail r v} (h : Lineage r j) (c : GeneratorCoset v.H)
      (K : Subgroup (v.ambient c)) (s : Seeds K) : Lineage r (j.residual c K s)


theorem Lineage.thin {j : Trail r a} (h : Lineage r j) (hr : r.Thin) : a.Thin := by
  induction h with
  | first => exact hr
  | restrict _ _ ih => exact ih
  | replay _ _ ih => exact ih
  | child _ _ _ t _ => exact t
  | tail _ _ _ _ ih => exact ih

end Trail

end Node

end GI.LogSquared.FrameRAM
end
