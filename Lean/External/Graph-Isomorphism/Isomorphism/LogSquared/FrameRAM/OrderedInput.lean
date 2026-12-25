module

public import Isomorphism.LogSquared.FrameRAM.OrderedPair
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Read the ordered coset representative and the stabilizer generators for a table cell -/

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

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

abbrev atRow {s : Sheet} (i : s.Mark) := s.repr.comp (s.stop i).subtype

structure Ordered (Γ : Formula.Context α) {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    (D : ∀ i, (b i).node.Book (l i)) (w : ∀ i, (b i).Hit)
    (x : ∀ i, (b i).Mark) (t : ∀ i, (b i).group) : Prop extends Display Γ (b := b) D where
  mark : Word Γ (fun i => name (D i) (x i))
  tail : Scan.Table Γ (fun i => (b i).repr (t i))
  stabilizer : PermList Γ (fun i => (stabilizerGens (D i) (w i) (x i)).map (atRow (x i)))

theorem Display.ordered (h : Display Γ (b := b) D)
    (hx : Word Γ (fun i => name (D i) (x i))) (j : ∀ i, (w i).Column (D i) (x i))
    (hj : Num Γ (fun i => (j i).val)) :
    Ordered Γ D w x (fun i => (w i).turn (D i) (x i) (j i)) := by
  obtain ⟨v,s⟩ := h.traverse w x hx
  have ht := Atom.Probe.get (l := fun i => (w i).turns (D i) (x i))
    (f := fun i => ⇑(b i).repr) v h.data.degree (i := j) hj
  refine ⟨h,hx,ht,?_⟩
  apply Word.congr s
  intro i
  simp only [stabilizerGens,asMembers,List.map_map]
  exact congrArg (Codec.permutation _).list.put
    (List.attach_map_val (l := (w i).stabilizers (D i) (x i)) (f := ⇑(b i).repr)).symm

theorem Ordered.restore (h : Ordered Γ D w x t) (r : ∀ i, PairReply (w i) (x i) (t i))
    (hr : Word Γ (fun i => Solvable.reply (atRow (x i)) (r i).answer)) :
    Word Γ (fun i => (b i).code (r i).restore) :=
  sharedShift (fun i => (b i).repr) (fun i => ((b i).stop (x i)).subtype)
    t (fun i => (r i).answer) h.data.degree h.tail hr

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
