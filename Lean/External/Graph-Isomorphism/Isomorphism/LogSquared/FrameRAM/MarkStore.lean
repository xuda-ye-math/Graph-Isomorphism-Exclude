module

public import Isomorphism.LogSquared.FrameRAM.MarkActual

@[expose] public section

/-! # Write the saved matrix in two bounded loops over the actual source rows and orbit lists -/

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

variable {w : ∀ i, (b i).Hit} {M : ∀ i, Matrix (D i) (w i)}

theorem writeFin {n : α → ℕ} {f : ∀ i, Fin (n i) → Bits}
    (hn : Num Γ n) (r : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun i => book (List.finRange (n i)) (f i)) := by
  refine Archive.visible (f := f) (l := fun i => List.finRange (n i))
    (hn.congr fun _ => List.length_finRange.symm) ?_
  let u := fun z : Σ i, Fin (List.finRange (n i)).length =>
    (⟨z.1,(List.finRange (n z.1)).get z.2⟩ : Σ i, Fin (n i))
  apply r.pull u id
  rintro (_|k) z
  · simp only [u,List.get_eq_getElem,List.getElem_finRange]
    rfl
  rfl

theorem Display.saveLine (h : Display Γ (b := b) D)
    (x : ∀ i, (b i).Mark) (hx : Word Γ (fun i => name (D i) (x i)))
    (hw : Word (Γ.bindFin fun i => ((w i).turns (D i) (x i)).length)
      (fun z => (b z.1).code ((M z.1).answer (x z.1) z.2))) :
    Word Γ (fun i => (M i).line (x i)) := by
  have v := (h.traverse w x hx).1
  exact writeFin (f := fun i j => (b i).code ((M i).answer (x i) j))
    (Atom.Probe.count (l := fun i => (w i).turns (D i) (x i))
      (f := fun i => ⇑(b i).repr) v) hw

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
