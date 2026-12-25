module

public import Isomorphism.LogSquared.FrameRAM.Leaf

@[expose] public section

/-! # Read a group element on the entire prime basis -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay GI.RAM.Quartic.Elimination

theorem Data.forward (h : Data Γ a) (g : ∀ i, (a i).H)
    (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    BlockRun.Forward (fun i => (a i).B.space) (fun i => (a i).B.field)
      (fun i => (a i).operator (g i)) Γ := by
  let l := fun i => (a i).tape.gens
  let n := fun i => (l i).length
  have w := Nonunit.basis_rows (fun i => ExtensionRows.tower (a i).B.field (a i).B.space)
    h.field.prime (h.n.mul h.field.size)
  have x := all_rows (p := fun i => (a i).p) (V := fun i => (a i).V)
    (cs := fun i => (a i).tape.tests) (xs := l) h.scalar.width w
  have y := h.move (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
    (fun z => g z.1) (fun z => (l z.1).get z.2) (hg.liftFin n) x
  exact map_rows (p := fun i => (a i).p) (V := fun i => (a i).V)
    (cs := fun i => (a i).tape.tests) (l := l) (fun i => (a i).operator (g i))
    (count (p := fun i => (a i).p) (V := fun i => (a i).V) (xs := l)
      (cs := fun i => (a i).tape.tests) w) y

end Node

end GI.LogSquared.FrameRAM
end
