module

public import Isomorphism.LogSquared.FrameRAM.CascadeGrid

@[expose] public section

/-! # One live screen from the table of ordered comparisons -/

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

section
variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l} {w : b.Hit}

def filters (D : b.node.Book l) (main : CFSG) (m : b.node.Meets) (n : ℕ) (hi : b.K.index ≤ n)
    (g : ∀ z : b.Hit, Grid D z) : b.node.FilterRun b.B :=
  ⟨b.s,b.correct,b.reply,l,D,g,main,m,n,hi⟩

theorem equal (x y : b.Hit) : x = y := by
  obtain ⟨c,h⟩ := x
  obtain ⟨d,k⟩ := y
  obtain rfl := Option.some.inj (h.symm.trans k)
  rfl

def wholeGrid (g : Grid D w) (z : b.Hit) : Grid D z := (equal w z) ▸ g

theorem issued_hit (g : Grid D w) :
    Sheet.issued (b := b) (wholeGrid g) = g.children := by
  unfold Sheet.issued
  split
  · next h => have := h.symm.trans w.eq; contradiction
  · next c h =>
    generalize e : (⟨c,h⟩ : b.Hit) = y
    obtain rfl := equal w y
    rfl
end

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap)) (h : Bridge Γ r b p)
include board cuts ready cap h

theorem live (d : Display Γ (b := b) D) (w : ∀ i, (b i).Hit) (f : α → Policy) (main : CFSG)
    (hi : ∀ i, (b i).K.index ≤ (b i).costCap) :
    Yield Γ f (Y := fun i => (b i).node.FilterRun (b i).B)
      (fun i z => (b i).node.output z.result.answer)
      (fun i z l => Bill (r i) (b i) l z.children) := by
  obtain ⟨s,g,k,v⟩ := populate (R := R) (p := p) board cuts ready cap h d w f
  let z := fun i => filters (b := b i) (D i) main (R i).meets (b i).costCap (hi i)
    (wholeGrid (g i))
  refine ⟨fun i => (Grid.places (D i) (w i)).flatMap (s i),z,?_,?_⟩
  · refine finish (matrix (s := s) (g := g) (f := f) d k) ?_
    intro β Δ e inc hw
    let M := fun i => (g (e i)).matrix
    let T := fun i => (M i).result (R (e i)).meets (b (e i)).costCap (hi (e i))
    have m := (d.pull inc).result (w := fun i => w (e i)) (M := M)
      (f := fun i => (R (e i)).meets) hw
      (Model.Ready.meets (a := fun i => (b (e i)).node) (p := fun i => p (e i))
        (R := fun i => R (e i)) (Model.Ready.pull (p := p) (R := R) ready inc))
      (fun i => (b (e i)).costCap) (cap.weaken inc) (fun i => hi (e i))
    apply ((d.pull inc).toRead.filter (fun i => w (e i)) T main m).congr
    intro i
    exact congrArg (b (e i)).node.output
      (good main (b (e i)) (fun y => ((wholeGrid (g (e i)) y).matrix).result
        (R (e i)).meets (b (e i)).costCap (hi (e i))) (w (e i))).symm
  intro i
  change Bill _ _ _ (Sheet.issued (b := b i) (wholeGrid (g i)))
  rw [issued_hit,Grid.children,Grid.bills,List.flatMap_map]
  exact Bill.collect _ (v i)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
