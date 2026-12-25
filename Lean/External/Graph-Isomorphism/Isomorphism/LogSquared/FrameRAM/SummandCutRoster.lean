module

public import Isomorphism.LogSquared.FrameRAM.SummandCutPure
public import Isomorphism.LogSquared.FrameRAM.SubtableRead

@[expose] public section

/-! # Number the surviving factors by stable restriction of the cursor order -/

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
variable (s : Division)
abbrev key (j : s.live) : Index s.P := j.val

theorem unique : Function.Injective s.key := Subtype.val_injective

abbrev order : CoverTable s.live := Subtable.table s.key s.sites s.unique

theorem range (i : Index s.P) : i ∈ Set.range s.key ↔ i ∉ s.cut :=
  ⟨by rintro ⟨j,rfl⟩; exact j.property, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩

namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem survivors : Subtable.Read Γ (fun i => (s i).key)
    (fun i => (s i).sites) (fun i => (s i).unique) :=
  Subtable.read _ _ h.count ((bit_not h.removedAll).congr
    fun z => congrArg bit (propext ((s z.1).range _).symm))

theorem size : Num Γ (fun i => (s i).order.rows.length) := h.survivors.count

theorem original (j : ∀ i, (s i).live)
    (hj : Num Γ (fun i => Roster.rank (s i).order (j i))) :
    Num Γ (fun i => Roster.rank (s i).sites (j i).val) :=
  h.survivors.rank j hj

theorem list :
    Num (Γ.bindFin fun i => (s i).order.rows.length)
      (fun z => Roster.rank (s z.1).sites ((s z.1).order.rows.get z.2).val) :=
  by
    let n := fun i => (s i).order.rows.length
    exact (h.lift n).original (fun z => (s z.1).order.rows.get z.2)
      ((Num.finIndex Γ n).congr fun z => (Roster.rank_at (s z.1).order z.2).symm)

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
