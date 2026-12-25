module

public import Isomorphism.LogSquared.FrameRAM.OrderedChecks
public import Isomorphism.LogSquared.FrameRAM.OrderedVectors

@[expose] public section

/-! # Evaluate preserving tests over the extension field with prime-coordinate input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

abbrev scalarRow (v : Node) := BasisRAM.vector v.scalarBasis

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
namespace Read
variable {b : α → Sheet} (h : Read Γ b)
include h

theorem preserveValue (j : ∀ i, Fin (b i).checks.length) (hj : Num Γ (fun i => (j i).val))
    (u : ∀ i, (b i).node.C)
    (hu : Word Γ (fun i => (b i).node.scalarRow (u i))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (b i).node.B.field).tests
      ((b i).checks.get (j i) (u i))) := by
  let q := fun i => (b i).number (j i)
  let v := fun i => (b i).rs.get (q i).divNat
  have n := h.data.n
  obtain ⟨a,d⟩ := TowerReduction.splitIndex n q hj
  have hv := Elimination.row_at (cs := fun i => (b i).node.tape.tests)
    (xs := fun i => (b i).rs) h.ambientWidth h.sourceSpan (i := fun i => (q i).divNat) a
  have w := h.data.actValue u v hu hv
  let field := fun i => (b i).node.B.field
  let c := fun i => (b i).node.B.space
  have image := LightRAM.AlgebraRound.reduce c h.data.field n _ h.sourceSpan
    (fun i => op (u i) • v i) w
  apply (TowerReduction.extract (b := field) c h.data.field.size _
    image (fun i => (q i).modNat) d).congr
  intro i
  rw [Sheet.check_apply]

theorem family : LightRAM.LinearTests.Family (fun i => (b i).node.B.coeff) (fun i => (b i).node.B.field)
    (fun i => (b i).checks) Γ := by
  intro β Δ e inc j hj γ Θ f nxt u hu
  have a := h.pull inc
  exact (a.pull nxt).preserveValue (fun i => j (f i))
    (hj.weaken nxt) u hu

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end
