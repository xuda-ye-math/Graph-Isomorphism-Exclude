module

public import Isomorphism.LogSquared.FrameRAM.Single
public import GIMachine.Quartic.Solvable.Inspect.Cuts

@[expose] public section

/-! # Produce all test rows in cyclic, coordinate and scalar order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

namespace Leaf
variable (s : Leaf)

attribute [local instance] Node.restrict Node.tower dec
variable {b : α → Leaf}
namespace Given
variable (h : Given Γ b)
include h

open GI.RAM.Quartic.Elimination

theorem cyclicRowsWord (x : ∀ i, (b i).a.V) (hx : Word Γ (fun i => (b i).a.put (x i))) :
    Word Γ (fun i => (b i).job.rows (expandRows
      (V := End (b i).a.F (b i).a.V) (Coordinates.readBasis (b i).a.B.field).gens
      (ProjectiveRight.endRows (b i).a.B.space ((b i).a.orbit (x i))))) := by
  let : ∀ i, Module (b i).a.Z (End (b i).a.F (b i).a.V) :=
    fun i => Module.compHom _ (algebraMap (b i).a.Z (b i).a.F)
  let : ∀ i, IsScalarTower (b i).a.Z (b i).a.F (End (b i).a.F (b i).a.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let l := fun i => (b i).a.orbit (x i)
  let n := fun i => (l i).length
  let f := fun i (v : (b i).a.V) => expandRows (V := End (b i).a.F (b i).a.V)
    (Coordinates.readBasis (b i).a.B.field).gens
    ((List.finRange (b i).a.B.n).map (rankOne (b i).a.B.space v))
  have w := h.node.cyclic x hx
  have hn := count (p := fun i => (b i).a.p) (V := fun i => (b i).a.V)
    (cs := fun i => (b i).a.tape.tests) (xs := l) w
  have r := all_rows (p := fun i => (b i).a.p) (V := fun i => (b i).a.V)
    (cs := fun i => (b i).a.tape.tests) (xs := l) h.node.scalar.width w
  have z := (h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩).single
    (fun j => (l j.1).get j.2) r
  apply (Inspect.collect (p := fun i => (b i).a.p)
    (V := fun i => End (b i).a.F (b i).a.V)
    (fun i => (b i).job.N.coords.tests) l f hn z).congr
  intro i
  simp only [ProjectiveRight.endRows,expandRows,List.flatMap_assoc]
  rfl

end Given

end Leaf

end GI.LogSquared.FrameRAM
end
