module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyAxes
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyCompress

@[expose] public section

/-! # Charge the full list on the faithful comparison group and compress it once -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem generators :
    PermList Γ (fun i => (a i).seeds.map (a i).act) := by
  have w := (h.first.append h.second).append h.third
  apply Word.congr w
  intro i
  exact congrArg (Codec.permutation (a i).degree).list.put
    (((a i).seedMap.trans (a i).columns).symm)

theorem basis :
    PermList Γ (fun i => (a i).basis.entries.map (a i).act) := by
  have w := h.generators.compressed h.degreeTotal
  exact Word.congr w (fun i => congrArg (Codec.permutation (a i).degree).list.put
    (a i).basis_map.symm)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
