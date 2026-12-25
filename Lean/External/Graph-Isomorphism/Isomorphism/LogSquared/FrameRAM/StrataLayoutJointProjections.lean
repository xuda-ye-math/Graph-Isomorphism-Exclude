module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointLists
public import Isomorphism.LogSquared.FrameRAM.ChannelRead

@[expose] public section

/-! # The old and new projections retain the full kernels -/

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
open Node.Summand.Assembly GI.LogSquared.CoreRAM GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible GI.LogSquared.Wide.Wire

variable (a : Junction)

abbrev earlier := a.action.comp a.old
abbrev later := a.q.play.comp a.next

theorem firstBlock (g : a.joint) (j : Fin a.n) :
    a.act g (Fin.castAdd a.q.degree j) = Fin.castAdd a.q.degree (a.earlier g j) :=
  First.Lift.left (a.earlier g,a.later g) j

theorem lastBlock (g : a.joint) (j : Fin a.q.degree) :
    a.act g (Fin.natAdd a.n j) = Fin.natAdd a.n (a.later g j) :=
  First.Lift.right (a.earlier g,a.later g) j

def exitOld : Channel :=
  ⟨a.joint,a.S,a.degree,a.n,a.act,a.action,
    a.injective,a.faithful,a.old,a.ontoOld,a.basis⟩

def exitNew : Channel :=
  ⟨a.joint,a.q.G,a.degree,a.q.degree,a.act,a.q.play,
    a.injective,a.q.faithful,a.next,a.ontoNext,a.basis⟩
namespace Read
variable {α : Type} {Γ : Formula.Context α} {b : α → Junction}
variable (h : Read Γ b)
include h

theorem earlier (g : ∀ i, (b i).joint)
    (w : Scan.Table Γ (fun i => (b i).act (g i))) :
    Scan.Table Γ (fun i => (b i).earlier (g i)) :=
  Atom.Pointwise.left_table (n := fun i => (b i).n) (m := fun i => (b i).q.degree)
    h.degree w (fun i => (b i).firstBlock (g i))

theorem later (g : ∀ i, (b i).joint)
    (w : Scan.Table Γ (fun i => (b i).act (g i))) :
    Scan.Table Γ (fun i => (b i).later (g i)) :=
  suffix (n := fun i => (b i).n) (m := fun i => (b i).q.degree)
    h.degree h.terms w (fun i => (b i).lastBlock (g i))

end Read
end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
