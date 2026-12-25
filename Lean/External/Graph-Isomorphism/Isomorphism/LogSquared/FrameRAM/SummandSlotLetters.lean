module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotFixed
public import Isomorphism.LogSquared.FrameRAM.SummandSlotMatrix

@[expose] public section

/-! # Both readable alphabets on a primary pair -/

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
namespace Slot
open GI.LogSquared.Positions
abbrev forms (u : Slot) := transport u.vectors u.D.dual

namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem formLength : Num Γ (fun i => (u i).forms.rows.length) :=
  h.length.congr fun i => (List.length_map (u i).D.dual).symm

theorem vector (g : ∀ i, (u i).D.position) (v : ∀ i, (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hv : Num Γ (fun i => Roster.rank (u i).vectors (v i))) :
    Num Γ (fun i => bit (g i ∈ (u i).D.action.vectors.stabilizer (v i))) :=
  (h.test g v hg hv false).congr fun i => congrArg bit
    (propext (fixedVector (u i).D (g i) (v i)).symm)

theorem form (g : ∀ i, (u i).D.position) (v : ∀ i, Dual (u i).D.model.field (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hv : Num Γ (fun i => Roster.rank (u i).forms (v i))) :
    Num Γ (fun i => bit (g i ∈ (Movement.dual (u i).D.action).vectors.stabilizer (v i))) := by
  let x := fun i => (u i).D.dual.symm (v i)
  have e (i) : (u i).D.dual (x i) = v i := (u i).D.dual.apply_symm_apply _
  have hx : Num Γ (fun i => Roster.rank (u i).vectors (x i)) :=
    hv.congr fun i => (congrArg (Roster.rank (u i).forms) (e i).symm).trans
      (transported (u i).vectors (u i).D.dual (x i))
  apply (h.test g x hg hx true).congr
  intro i
  exact congrArg bit ((propext (fixedForm (u i).D (g i) (x i)).symm).trans
    (congrArg (fun y => g i ∈ (Movement.dual (u i).D.action).vectors.stabilizer y) (e i)))

end Read
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
