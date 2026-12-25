module

public import Isomorphism.LogSquared.FrameRAM.TrailLift

@[expose] public section

/-! # Transporting the coordinate, point and frame tests through a lift -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a : Node} (j : Trail r a) (L : Ledger r) (g : a.H)

theorem quiet_iff (x : a.v.P.I) :
    r.quiet (j.chosen L g) (j.site x) ↔ a.quiet g x := by
  have h := j.quiet (r.v.q.incl (j.chosen L g)) x
  rw [projected] at h
  exact h

theorem fixes_iff (y : a.Y) :
    j.chosen L g ∈ (perm r.v.q.incl).stabilizer (j.points y) ↔
      g ∈ (perm a.v.q.incl).stabilizer y := by
  have h := j.fixes (r.v.q.incl (j.chosen L g)) y
  rw [projected] at h
  exact h

theorem vector_iff (v : a.axes.Vectors) :
    j.chosen L g ∈ r.axes.atVector (j.vec v) ↔ g ∈ a.axes.atVector v := by
  have h := j.vector (r.v.q.incl (j.chosen L g)) v
  rw [projected] at h
  exact h

theorem form_iff (v : a.axes.Forms) :
    j.chosen L g ∈ r.axes.atForm (j.dual v) ↔ g ∈ a.axes.atForm v := by
  have h := j.form (r.v.q.incl (j.chosen L g)) v
  rw [projected] at h
  change ((r.v.P.L.act (j.dual v).1).act
    ((r.v.q.incl (j.chosen L g)⁻¹).1 (j.dual v).1)).dualMap (j.dual v).2 = (j.dual v).2 ↔
    ((a.v.P.L.act v.1).act ((a.v.q.incl g⁻¹).1 v.1)).dualMap v.2 = v.2
  simp only [map_inv]
  exact h

theorem row_iff (y : a.axes.Frame) :
    j.chosen L g ∈ r.axes.row (j.larger y) ↔ g ∈ a.axes.row y := by
  erw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  simp only [List.forall_mem_map]
  apply and_congr
  · exact forall_congr' fun v => forall_congr' fun _ => j.vector_iff L g v
  exact forall_congr' fun v => forall_congr' fun _ => j.form_iff L g v
end Trail

end Node

end GI.LogSquared.FrameRAM
end
