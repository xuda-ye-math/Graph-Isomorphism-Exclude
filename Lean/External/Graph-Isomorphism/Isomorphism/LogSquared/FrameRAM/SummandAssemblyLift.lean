module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStream

@[expose] public section

/-! # Read each retained lift and both input lists on the old domain -/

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

theorem old (j : ∀ i, (a i).s.live) (g : ∀ i, (a i).T (j i))
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i)))
    (hg : Num Γ (fun i => Roster.rank ((a i).atSite (j i)).labels (g i))) :
    Scan.Table Γ (fun i => (a i).s.act ((a i).lift (j i) (g i))) := by
  let v := fun i => (a i).atSite (j i)
  let x := fun i => (v i).D.first (g i)
  have w := h.localRead j hj
  have q := (w.parts g hg).1
  have k := w.full.entry (fun i => (v i).image.display.rank (x i))
    (q.congr fun i => (v i).left_rank (x i))
  exact Word.congr k (fun _ => rfl)

theorem radial : PermList Γ (fun i => (a i).radical.map (a i).radial) :=
  Word.congr h.radical fun i => congrArg (Codec.permutation _).list.put (a i).radicalMap.symm

theorem extendLeft (l : ∀ i, List (a i).s.group)
    (v : PermList Γ (fun i => (l i).map (a i).s.act)) :
    PermList Γ (fun i => (l i).map (a i).thirdColumn) :=
  transform (X := fun i => ↥(a i).s.group) (n := fun i => (a i).N)
    (m := fun i => (a i).degree) l (fun i => (a i).s.act)
    (fun i => (a i).thirdColumn) h.degree v (fun k x hx => (h.extend k).drop x hx)

theorem second : PermList Γ (fun i => (a i).radical.map (a i).secondColumn) :=
  h.withTail (fun i => (a i).radical) h.radial

theorem third : PermList Γ (fun i => (a i).defect.map (a i).thirdColumn) :=
  h.extendLeft (fun i => (a i).defect) h.defect

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
