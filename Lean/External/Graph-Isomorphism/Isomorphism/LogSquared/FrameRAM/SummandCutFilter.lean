module

public import Isomorphism.LogSquared.FrameRAM.SummandCutRead

@[expose] public section

/-! # Evaluate the size and native-type filters on the actual regular deck -/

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
namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem removed (j : ∀ i, Index (s i).P)
    (hj : Num Γ (fun i => Roster.rank (s i).sites (j i))) :
    Num Γ (fun i => bit (j i ∈ (s i).cut)) := by
  have a := h.access j hj
  have t := Cap.fixed_power ((Num.const Γ 512).mul (Cap.log_num (h.radius.add (Num.const Γ 2)))) 2
  have b := MatchPlay.empty_scan a.ready
  apply ((Cap.log_num a.count).iteLe t (Num.const Γ 1) b).congr
  intro i
  change (if Nat.clog 2 ((s i).table (j i)).rows.length ≤
    (512 * Nat.clog 2 ((s i).v.z.r+2))^2 then 1
    else bit (Models.scan ((s i).table (j i)).rows = none)) = _
  rw [cut,discarded_iff,screenModel]
  split
  · exact (bit_eq _).mpr rfl |>.symm
  · rfl

theorem removedAll :
    Num (Γ.bindFin fun i => (s i).sites.rows.length)
      (fun z => bit ((s z.1).sites.rows.get z.2 ∈ (s z.1).cut)) := by
  let n := fun i => (s i).sites.rows.length
  exact (h.lift n).removed (fun z => (s z.1).sites.rows.get z.2)
    ((Num.finIndex Γ n).congr fun _ => (Roster.rank_at _ _).symm)

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
