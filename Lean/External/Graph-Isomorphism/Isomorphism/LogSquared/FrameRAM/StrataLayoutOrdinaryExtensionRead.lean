module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtensionProbe
public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionRead

@[expose] public section

/-! # Read the coefficient inclusion from its action on a single nonzero vector -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}
variable (u : Read Γ d) (r : ∀ i, (d i).Live) (h : ∀ i, (d i).Central)
include u

theorem Read.extension : Plane.Extension.Visible Γ (d := fun i => (d i).d)
    (fun i => (d i).extension (r i) (h i)) := by
  have k := u.centralList.field (fun i => (d i).kernel_field (r i) (h i))
  let j := fun i => (⟨0,(d i).nonempty_axis (r i)⟩ : Fin (d i).d.n)
  have ej : Num Γ (fun i => (j i).val) := Num.const _ 0
  have a := u.left.toRead.evaluation j ej
  have b := k.evaluation j ej
  refine ⟨u.left.toRead,k.scalars.field,a.source,b.source,a.source.collect _ _ ?_⟩
  let m := fun i => (d i).d.e
  let f := fun i => (d i).extension (r i) (h i)
  have w := (a.liftFin m).atBasis Sigma.snd (Num.finIndex Γ m)
  exact (b.liftFin m).back (fun z => ((d z.1).native (r z.1) (h z.1)).separates (j z.1))
    (fun z => (f z.1).embed ((d z.1).d.b z.2)) (w.congr (fun z =>
      congrArg (BasisRAM.vector (d z.1).d.c)
        ((d z.1).evaluation_agrees (r z.1) (h z.1) (j z.1) _).symm))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
