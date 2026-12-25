module

public import Isomorphism.LogSquared.FrameRAM.PlaneOperators
public import Isomorphism.LogSquared.FrameRAM.PlanePush

@[expose] public section

/-! # Solve the prime equations within the space of field-linear operators -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.FiniteAlgebra.Dispatch
open Summand.Assembly.Primary
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (x u : d.Flat)

abbrev raw (d : Plane p) := Operators.basis d.c

def Flat.system :=
  (requirements (BasisRAM.axes d.c) x.rows u.rows).comp d.includeMap

def Flat.rhs : End (ZMod p) d.V × End (ZMod p) d.V :=
  (0,constraint (BasisRAM.axes d.c) (x.rows ++ u.rows) u.rows 1)

def Flat.project : d.maps :=
  ((BasisRAM.axes d.opRows).solve (BasisRAM.axes (productBasis d.raw d.raw))
     (x.system u) (x.rhs u)).getD 0

theorem Flat.eqns (T : d.maps) : x.system u T = x.rhs u ↔ Projects u.U x.U T := by
  rw [system,LinearMap.comp_apply,rhs,requirements_exact,u.spans,x.spans]
  unfold Projects
  rw [← Submodule.restrictScalars_sup]
  rfl

theorem Flat.projects : Projects u.U x.U (x.project u) := by
  obtain ⟨T,ht⟩ := Projects.exists_for u.U x.U
  exact (x.eqns u _).mp ((BasisRAM.axes d.opRows).solve_getD _ _ _ ⟨T,(x.eqns u T).mpr ht⟩)
end Plane

end Node

end GI.LogSquared.FrameRAM
end
