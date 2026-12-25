module

public import Isomorphism.LogSquared.LightRAM.RowChecks

@[expose] public section

/-! # Compute every test of the coefficient subalgebra preserving the source span -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower

namespace Job
variable (t : Job)

abbrev algebraFrame := tower t.B.e t.N.a
abbrev algebraChart := Coordinates.fromBasis t.algebraFrame
abbrev algebraRow (u : t.N.C) := Elimination.row t.algebraChart.tests u
theorem toOpposite (u : t.N.C) : t.algebraRow u = t.coeffRow (op u) := by
  simp only [algebraRow,algebraChart,algebraFrame,coeffRow,coeffBasis,
    Elimination.row,Elimination.values,Coordinates.fromBasis,List.map_map,
    Function.comp_def,Basis.coord_apply]
  rfl
end Job

namespace View
variable {b : α → RowCut} (h : View aux Γ b)
include h

theorem preserveValue (j : ∀ i, Fin (b i).checks.length) (hj : Num Γ (fun i => (j i).val))
    (u : ∀ i, (b i).x.N.C)
    (hu : Word Γ (fun i => (b i).x.algebraRow (u i))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (b i).x.B.e).tests
      ((b i).checks.get (j i) (u i))) := by
  let q := fun i => (b i).number (j i)
  let v := fun i => (b i).rs.get (q i).divNat
  have n := h.visible.data.n
  obtain ⟨a,d⟩ := TowerReduction.splitIndex n q hj
  have hv := Elimination.row_at (cs := fun i => (b i).x.native.tests)
    (xs := fun i => (b i).rs) h.ambientWidth h.sourceSpan (i := fun i => (q i).divNat) a
  have w := h.visible.applyCoefficient (fun i => op (u i)) v
    (hu.congr fun i => (b i).x.toOpposite _) hv
  let field := fun i => (b i).x.B.e
  let c := fun i => (b i).x.N.b
  have image := AlgebraRound.reduce c h.visible.field n _ h.sourceSpan
    (fun i => op (u i) • v i) w
  apply (TowerReduction.extract (b := field) c h.visible.field.size _
    image (fun i => (q i).modNat) d).congr
  intro i
  rw [RowCut.check_apply]

theorem family : LinearTests.Family (fun i => (b i).x.N.a) (fun i => (b i).x.B.e)
    (fun i => (b i).checks) Γ := by
  intro β Δ e inc j hj γ Θ f nxt u hu
  have a := h.pull (Δ := Δ) e inc.port inc.value
  exact (a.pull (Δ := Θ) f nxt.port nxt.value).preserveValue (fun i => j (f i))
    (hj.weaken nxt) u hu

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
