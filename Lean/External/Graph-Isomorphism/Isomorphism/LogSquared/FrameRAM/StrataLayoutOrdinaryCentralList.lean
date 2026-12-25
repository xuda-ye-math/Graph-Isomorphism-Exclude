module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySeriesRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCenter
public import Isomorphism.LogSquared.FrameRAM.MovesFieldRead

@[expose] public section

/-! # Generators of the actual kernel algebra with all base scalars -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {s : Session} (t : Ordinary s)

abbrev centralList : Moves s.p where
  V := t.d.V
  n := t.d.n
  b := t.d.c
  steps := t.d.units ++ s.rows.map t.liftAt
variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

variable (h : Read Γ d)
include h

theorem Read.centralList : Moves.Read Γ (fun i => (d i).centralList) := by
  have a := h.left.toRead.scaled
  let l := fun i => (s i).rows
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (s i).old) h.src.kernel
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have q := Atom.Probe.entries (l := l) (f := fun i => (s i).old) h.src.kernel h.src.degree
  have w := (h.pull inc).linear (fun z => (l z.1).get z.2) q
  let v := fun i g => (d i).centralList.entry ((d i).liftAt g)
  have t := Affine.collect Codec.nat.list.list l v hn w.images
  refine ⟨a.base,(a.size.add hn).congr (fun i =>
    ((List.length_append (as := (d i).d.units) (bs := (l i).map (d i).liftAt)).trans
      (congrArg ((d i).d.units.length + ·) (List.length_map _))).symm),?_⟩
  let u := fun i => (d i).d.units.map (d i).centralList.entry
  have r := Moves.append Codec.nat.list.list u _ a.written t a.size hn
    (fun _ => List.length_map _) (fun _ => List.length_map _)
  apply r.congr
  intro i
  exact congrArg Codec.nat.list.list.list.put ((congrArg (u i ++ ·)
    (List.map_map (l := l i) (f := (d i).liftAt) (g := (d i).centralList.entry)).symm).trans
      List.map_append.symm)


end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
