module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointRead

@[expose] public section

/-! # Both lists of generators have bounded permutation encodings -/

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
namespace Junction
namespace Read
variable {α : Type} {Γ : Formula.Context α} {b : α → Junction}
variable (h : Read Γ b)
include h

open Node.Summand.Assembly

theorem paired (x : ∀ i, (b i).S) (hx : Scan.Table Γ (fun i => (b i).action (x i))) :
    Scan.Table Γ (fun i => (b i).left (x i)) :=
  Node.Summand.Assembly.combine h.degree h.terms hx (Board.layout h.board.toRead
    (h.mate (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ x hx))

theorem axes (x : ∀ i, (b i).q.G) (hx : Scan.Table Γ (fun i => (b i).q.play (x i))) :
    Scan.Table Γ (fun i => (b i).right (x i)) :=
  Node.Summand.Assembly.combine h.degree h.terms (neutralImage (fun i => (b i).action) h.degree) hx

theorem pairs : PermList Γ (fun i => (b i).pairs.map (b i).act) := by
  have p := transform (X := fun i => (b i).S) (n := fun i => (b i).n)
    (m := fun i => (b i).degree) (fun i => (b i).seeds) (fun i => (b i).action)
    (fun i => (b i).left) h.degree h.seeds (fun k => (h.lift k).paired)
  have s := transform (X := fun i => (b i).q.G) (n := fun i => (b i).q.degree)
    (m := fun i => (b i).degree) (fun i => (b i).q.axes) (fun i => (b i).q.play)
    (fun i => (b i).right) h.terms h.board.defects (fun k => (h.lift k).axes)
  exact Word.congr (p.append s) fun i => congrArg
    (Codec.permutation (b i).degree).list.put (b i).pairMap.symm

theorem basis : PermList Γ (fun i => (b i).basis.entries.map (b i).act) :=
  Word.congr (h.pairs.compressed h.total) fun i =>
    congrArg (Codec.permutation (b i).degree).list.put (b i).basisMap.symm

end Read
end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
