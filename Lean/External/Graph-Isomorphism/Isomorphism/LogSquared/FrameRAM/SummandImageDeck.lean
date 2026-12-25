module

public import Isomorphism.LogSquared.FrameRAM.SummandImageAccess

@[expose] public section

/-! # Read the multiplication of perfect images from stored ambient lifts -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Fibre
namespace Read
variable {w : α → Task} (h : Read Γ w)
include h
theorem mul (x y : ∀ i, (w i).target)
    (hx : Num Γ (fun i => ((w i).display.rank (x i)).val))
    (hy : Num Γ (fun i => ((w i).display.rank (y i)).val)) :
    Num Γ (fun i => ((w i).display.rank (x i * y i)).val) := by
  let f := fun i => (w i).lift
  have tx := h.entry (fun i => (w i).display.rank (x i)) hx
  have ty := h.entry (fun i => (w i).display.rank (y i)) hy
  have ht : Scan.Table Γ (fun i => (w i).u (f i (x i) * f i (y i))) := by
    apply Word.congr (tx.mul ty h.degree)
    intro i
    simp only [map_mul]
    rfl
  apply (h.locate (x := fun i => f i (x i) * f i (y i)) ht).congr
  intro i
  dsimp only [f]
  rw [map_mul,Task.section_eq,Task.section_eq]

theorem mark (x : ∀ i, (w i).target)
    (hx : Num Γ (fun i => ((w i).display.rank (x i)).val)) :
    Scan.Table Γ (fun i => (w i).display.act (x i)) := by
  let n := fun i => (w i).display.n
  have he := h.extend n
  apply Scan.table h.count
  exact he.mul (fun z => x z.1) (fun z => (w z.1).display.rows.get z.2)
    (hx.liftFin n) ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val ((w z.1).display.rank.apply_symm_apply z.2)).symm)

theorem ready : MatchPlay.Ready Γ (fun i => MatchPlay.Deck.full (w i).display) := by
  refine ⟨h.count,?_⟩
  let n := fun i => (w i).display.n
  apply Atom.Probe.mapTables (l := fun i => (w i).display.rows)
    (fun i => (w i).display.act) h.count
  exact (h.extend n).mark (fun z => (w z.1).display.rows.get z.2)
    ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val ((w z.1).display.rank.apply_symm_apply z.2)).symm)
end Read
end Fibre

end Summand

end Node

end GI.LogSquared.FrameRAM
end
