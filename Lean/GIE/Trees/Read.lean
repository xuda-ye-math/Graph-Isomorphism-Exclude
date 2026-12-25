module

public import GIE.Trees.Drop

@[expose] public section

/-! # Only the two membership matrices change between depths -/

noncomputable section
namespace GIE.Trees

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces GIE.Cores

variable {G : ∀ i, Ink (n i)} {s : ∀ i, Layer (n i)} {x y : ∀ i, Fin (n i)}

namespace Ink

def code {v} (G : Ink v) := pair (board G.graph.Adj) (Arrays.code G.color)

structure Known (Γ : Context α) {n : α → ℕ} (G : ∀ i, Ink (n i)) : Prop where
  edge : Board Γ (fun i => (G i).graph.Adj)
  color : View Γ (fun i => (G i).color)

theorem read (h : Word Γ (fun i => (G i).code)) : Known Γ G :=
  ⟨(readPair h).1,(readPair h).2⟩

theorem Known.write (h : Known Γ G) : Word Γ (fun i => (G i).code) :=
  writePair h.edge h.color

theorem Known.order (h : Known Γ G) : Num Γ n := h.color.order

theorem Known.lift (h : Known Γ G) (k : α → ℕ) :
    Known (Γ.bindFin k) (fun z => G z.1) := ⟨h.edge.lift k,h.color.lift k⟩

theorem Known.adjoin (h : Known Γ G) (w : α → Bits) : Known (Γ.adjoin w) G :=
  ⟨h.edge.adjoin w,h.color.adjoin w⟩

end Ink

namespace Layer

def code {v} (s : Layer v) := pair (board fun i => (s i).part) (board fun i => (s i).mark)
def cap (v : ℕ) := 2*extent v (extent v 2)+1+extent v (extent v 2)

theorem size {v} (s : Layer v) : (code s).length ≤ cap v := by
  rw [code,pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Board.size _)) _) (Board.size _)

theorem cap_num (hn : Num Γ n) : Num Γ (fun i => cap (n i)) := by
  have h := extent_num hn (extent_num hn (.const _ 2))
  exact (((Num.const _ 2).mul h).add (.const _ 1)).add h

structure Known (Γ : Context α) {n : α → ℕ} (s : ∀ i, Layer (n i)) : Prop where
  part : Board Γ (fun i x => (s i x).part)
  mark : Board Γ (fun i x => (s i x).mark)

theorem read (h : Word Γ (fun i => code (s i))) : Known Γ s :=
  ⟨(readPair h).1,(readPair h).2⟩

theorem Known.write (h : Known Γ s) : Word Γ (fun i => code (s i)) :=
  writePair h.part h.mark

theorem Known.lift (h : Known Γ s) (k : α → ℕ) :
    Known (Γ.bindFin k) (fun z => s z.1) := ⟨h.part.lift k,h.mark.lift k⟩

theorem Known.piece (h : Known Γ s) (g : Ink.Known Γ G) (hx : Num Γ (fun i => (x i).val)) :
    Piece.Known Γ (fun i => (s i (x i)).draw (G i)) :=
  ⟨g.edge,g.color,Grid.row h.part (x := x) hx,Grid.row h.mark (x := x) hx⟩

theorem root_known (hn : Num Γ n) : Known Γ (fun i => root (n i)) := by
  have a := Truth.num (ix Γ n) (Num.const _ 0)
  constructor
  · apply Board.make hn hn
    exact a.iff fun z => by
      by_cases p : z.1.2.val = 0 <;> simp [root,p,Area.all,Area.blank]
  · apply Board.make hn hn
    exact (a.both a.neg).iff fun z => by
      by_cases p : z.1.2.val = 0 <;> simp [root,p,Area.all,Area.blank]

end Layer

end GIE.Trees
