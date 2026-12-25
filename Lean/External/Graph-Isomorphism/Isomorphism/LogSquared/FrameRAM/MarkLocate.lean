module

public import Isomorphism.LogSquared.FrameRAM.MarkLookup

@[expose] public section

/-! # Recover the exact saved column using only same-row comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

theorem Display.locate (h : Display Γ (b := b) D)
    (w : ∀ i, (b i).Hit) (x : ∀ i, (b i).Mark)
    (hx : Word Γ (fun i => name (D i) (x i)))
    (t : ∀ i, (b i).group) (ht : Scan.Table Γ (fun i => (b i).repr (t i))) :
    Num Γ (fun i => ((w i).locate (D i) (x i) (t i)).val) := by
  let L := fun i => (w i).turns (D i) (x i)
  let n := fun i => (L i).length
  let p := fun i => ⇑(b i).repr
  have v := (h.traverse w x hx).1
  have len := Atom.Probe.count (l := L) (f := p) v
  have g := Atom.Probe.entries (l := L) (f := p) v h.data.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine firstFin (n := n) (p := fun i => (w i).hitAt (D i) (x i) (t i)) len ?_
    (fun i => (w i).locate (D i) (x i) (t i))
    (fun i => (w i).located (D i) (x i) (t i))
    (fun i => ((w i).firstImage (D i) (x i) (t i)).choose_spec.2)
  have u := g.mul ((ht.liftFin n).inv (h.data.degree.liftFin n)) (h.data.degree.liftFin n)
  let y := fun z : Σ i, Fin (n i) => (L z.1).get z.2 * (t z.1)⁻¹
  have r : Scan.Table (Γ.bindFin n) (fun z => (b z.1).repr (y z)) :=
    Word.congr u fun z => by simp only [y,p,map_mul,map_inv]
  apply (h.stop x hx inc y r).congr
  intro z
  apply congrArg bit
  change ((L z.1).get z.2 * (t z.1)⁻¹ ∈ (b z.1).marks.stabilizer (x z.1)) = _
  rw [RightAction.mem_stabilizer,RightAction.act_mul,RightAction.act_eq_iff,inv_inv]
  exact propext eq_comm

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
