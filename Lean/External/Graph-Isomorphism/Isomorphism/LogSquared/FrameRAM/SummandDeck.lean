module

public import Isomorphism.LogSquared.FrameRAM.SummandLocate

@[expose] public section

/-! # Pass regular multiplication tables to the native-model search -/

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
namespace Access
variable {p : α → Plan} {j : ∀ i, (p i).I} (h : Access Γ p j)
include h

theorem mul (x y : ∀ i, (p i).T (j i))
    (hx : Num Γ (fun i => (((p i).display (j i)).rank (x i)).val))
    (hy : Num Γ (fun i => (((p i).display (j i)).rank (y i)).val)) :
    Num Γ (fun i => (((p i).display (j i)).rank (x i * y i)).val) := by
  let f := fun i => (p i).lift (j i)
  have tx := h.entry (fun i => ((p i).display (j i)).rank (x i)) hx
  have ty := h.entry (fun i => ((p i).display (j i)).rank (y i)) hy
  have ht : Scan.Table Γ (fun i => (p i).v.act (f i (x i) * f i (y i))) := by
    apply Word.congr (tx.mul ty h.degree)
    intro i
    simp only [map_mul]
    rfl
  apply (h.locate (x := fun i => f i (x i) * f i (y i)) ht).congr
  intro i
  dsimp only [f]
  rw [map_mul,Plan.section_eq,Plan.section_eq]

theorem mark (x : ∀ i, (p i).T (j i))
    (hx : Num Γ (fun i => (((p i).display (j i)).rank (x i)).val)) :
    Scan.Table Γ (fun i => ((p i).display (j i)).act (x i)) := by
  let n := fun i => ((p i).display (j i)).n
  have he := h.extend n
  apply Scan.table h.count
  exact he.mul (fun z => x z.1) (fun z => ((p z.1).display (j z.1)).rows.get z.2)
    (hx.liftFin n) ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val (((p z.1).display (j z.1)).rank.apply_symm_apply z.2)).symm)

theorem ready : MatchPlay.Ready Γ (fun i => (p i).deck (j i)) := by
  refine ⟨h.count,?_⟩
  let n := fun i => ((p i).display (j i)).n
  apply Atom.Probe.mapTables (l := fun i => ((p i).display (j i)).rows)
    (fun i => ((p i).display (j i)).act) h.count
  exact (h.extend n).mark (fun z => ((p z.1).display (j z.1)).rows.get z.2)
    ((Num.finIndex Γ n).congr fun z =>
      (congrArg Fin.val (((p z.1).display (j z.1)).rank.apply_symm_apply z.2)).symm)

end Access

end Summand

end Node

end GI.LogSquared.FrameRAM
end
