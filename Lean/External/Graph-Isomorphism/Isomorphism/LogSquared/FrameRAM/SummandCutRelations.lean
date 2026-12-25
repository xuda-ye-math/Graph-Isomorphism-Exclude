module

public import Isomorphism.LogSquared.FrameRAM.SummandCutSeries

@[expose] public section

/-! # Merge the computed commutators in the readable order and compress once -/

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

theorem defect (l : ∀ i, List (s i).group) (hl : PermList Γ (fun i => (l i).map (s i).act)) :
    PermList Γ (fun i => ((s i).defectRows (l i)).map (s i).act) := by
  let n := fun i => (s i).order.rows.length
  have b := (h.lift n).brackets (fun z => l z.1) (hl.liftFin n)
    (fun z => (s z.1).order.rows.get z.2)
    ((Num.finIndex Γ n).congr fun z => (Roster.rank_at (s z.1).order z.2).symm)
  have f := Atom.Probe.collect (l := fun i => (s i).order.rows)
    (fun i j => ((s i).brackets (l i) j).map (s i).act) h.size b
  apply Word.congr (f.compressed h.degree)
  intro i
  let v := s i
  have e := Atom.Grow.reduce_map v.view.D v.act
    (v.v.faithful.comp v.group.subtype_injective)
    (v.order.rows.flatMap (v.brackets (l i)))
  have eq := List.map_flatMap (l := v.order.rows) (f := ⇑v.act) (g := v.brackets (l i))
  exact congrArg (Codec.permutation v.v.degree).list.put
    (e.trans (congrArg compressGenerators eq)).symm

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
