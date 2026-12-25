module

public import Isomorphism.LogSquared.FrameRAM.CascadeGrades

@[expose] public section

/-! # Recovery of row cosets from the projected radical pass -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Sheet GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Auxiliary.SingleExponential.Double
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y} {r : α → Root} {f : α → Policy}
variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap)) (h : Bridge Γ r b p)
include board cuts ready cap h

set_option maxHeartbeats 520000 in
theorem ordered (f : α → Policy) (k : Ordered Γ D w x t) :
    Yield Γ f (Y := fun i => PairRun (D i) (w i) (x i) (t i))
      (fun i z => (b i).code z.result.restore) (fun i z l => Bill (r i) (b i) l z.dims) := by
  have v := k.project cuts board.mask
  have z := k.problem (m := fun i => (R i).meets) board.entry board.points board.mask
    (Model.Ready.meets (a := fun i => (b i).node) (p := p) (R := R) ready)
  have c : Anchor.ContextReady Γ x p :=
    ⟨l,ys,R,D,w,t,board,v,cuts,ready,k.book⟩
  obtain ⟨s,y,u,g⟩ := pair z v board c h (board.toRead.residual cuts board.mask x) cap f
  refine ⟨s,y,?_,g⟩
  apply finish u
  intro β Δ e inc he
  exact sharedShift (fun i => (b (e i)).repr) (fun i => ((b (e i)).stop (x (e i))).subtype)
    (fun i => t (e i)) (fun i => (y (e i)).result.answer)
    (k.data.degree.weaken inc) (k.tail.weaken inc) he
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
