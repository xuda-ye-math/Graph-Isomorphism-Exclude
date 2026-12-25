module

public import Isomorphism.LogSquared.FrameRAM.SummandCutAction
public import GITheory.Bound.Linked.Kernel

@[expose] public section

/-! # Generate exactly the joint defect on the fixed numbered domain -/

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
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
open GI.LogSquared.Positions
variable (s : Division)

abbrev depth := Fintype.card s.view.X ^ 2

def finalRows (j : s.live) : List s.group :=
  Terminal.derive s.view.D (pureGroup s.π j) (s.pure j) (s.pure_correct j)

theorem final_eq (j : s.live) :
    listGroup (s.finalRows j) = terminalAxis s.π s.depth j :=
  Terminal.derive_eq s.view.D _ _ _

variable (l : List s.group)
def brackets (j : s.live) : List s.group :=
  NormalList.bracket s.view.D.ρ s.view.D.points l (s.finalRows j) s.radicalRows

theorem bracket_eq (hl : listGroup l = ⊤) (j : s.live) :
    listGroup (s.brackets l j) = axisDefect s.π s.depth j := by
  have hn : (listGroup (s.finalRows j)).Normal := by
    rw [s.final_eq]
    exact terminal_normal _ _ _
  have hm : (listGroup s.radicalRows).Normal := by rw [s.radical_correct]; infer_instance
  exact (@NormalList.bracket_correct s.group s.view.X _ s.view.D.ρ _ _ _ s.view.D.points l s.view.D.faithful
    s.view.D.covers hl (s.finalRows j) s.radicalRows hn hm).trans
      (congrArg₂ (fun J K : Subgroup s.group => ⁅J,K⁆) (s.final_eq j) s.radical_correct)

def defectRows : List s.group := s.view.D.reduce (s.order.rows.flatMap (s.brackets l))

theorem defect_eq (hl : listGroup l = ⊤) :
    listGroup (s.defectRows l) = jointDefect s.π s.depth := by
  exact s.view.D.reduce_eq _ |>.trans ((GI.Faithful.Linked.flat_group _ s.order.all
    (s.brackets l)).trans (congrArg iSup (funext (s.bracket_eq l hl))))
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
