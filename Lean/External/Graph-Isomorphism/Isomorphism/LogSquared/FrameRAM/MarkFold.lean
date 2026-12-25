module

public import Isomorphism.LogSquared.FrameRAM.MarkEntry

@[expose] public section

/-! # Intersect the saved row answers for one silent coset in the ambient permutation numbering -/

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

open Coupling
variable {F : ∀ i, ∀ p : Pair (b i).group, p.Reply}
    (h : Display Γ (b := b) D) (r : Saved Γ M)
    (s : GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead.Service Γ (fun i => (b i).repr) F)
include h r s

theorem Display.fold (t : ∀ i, (b i).group) (ht : Scan.Table Γ (fun i => (b i).repr (t i))) :
    Word Γ (fun i => (b i).code ((M i).branch (t i) (F i))) :=
  s.chainMap (fun i => some ⟨(b i).kernel,t i⟩)
    (fun i => roster (b := b i) (D i)) (fun i x => (M i).entry x (t i))
    ((Word.bit Γ true).append (Word.append h.toRead.kernel ht)) h.list.count (h.column r t ht)

theorem Display.foldOn {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) (t : ∀ i, (b (e i)).group)
    (ht : Scan.Table Δ (fun i => (b (e i)).repr (t i))) :
    Word Δ (fun i => (b (e i)).code ((M (e i)).branch (t i) (F (e i)))) :=
  Display.fold (b := fun i => b (e i)) (l := fun i => l (e i))
    (D := fun i => D (e i)) (w := fun i => w (e i)) (M := fun i => M (e i))
    (F := fun i => F (e i)) (h.pull inc) (pullSaved r inc) (s.pull inc) t ht

theorem Display.finish (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    Word Γ (fun i => (b i).code ((M i).finish (F i) (n i) (hi i)).answer) := by
  let L := fun i => (w i).reps (n i)
  let p := fun i => ⇑(b i).repr
  let k := fun i => (L i).length
  have v := h.toRead.reps w n hn hi
  have len := Atom.Probe.count (l := L) (f := p) v
  have g := Atom.Probe.entries (l := L) (f := p) v h.data.degree
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact s.unionMap L (fun i t => (M i).branch t (F i)) len
    (h.foldOn r s inc (fun z => (L z.1).get z.2) g)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
