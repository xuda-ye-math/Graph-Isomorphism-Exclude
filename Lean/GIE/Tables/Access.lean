module

public import GIE.Tables.Root

@[expose] public section

/-! # Reconstructing pieces and child addresses from two bounded indices -/

noncomputable section
namespace GIE.Tables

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

open GIE.Lists GIE.Trees

variable {f : α → Round} {i j : ∀ x, Key (f x)} {d : α → ℕ}

theorem slots (h : Round.Known Γ f) : Num Γ (fun x => size (f x)) :=
  (Num.const Γ 2).mul h.body.size

theorem read_slot (h : Round.Known Γ f) (a : Num Γ (fun x => (i x).val)) (c : Num Γ d) :
    Piece.Known Γ (fun x => slot (f x) (d x) (i x)) := by
  obtain ⟨v,w⟩ := Columns.digits (m := fun _ => 2) (j := i) h.body.size a
  exact (h.body.side (s := fun x => (i x).divNat) v).piece
    (x := fun x => (i x).modNat) h.plan.width h.plan.degree h.plan.length h.plan.cap c w

theorem names (h : Round.Known Γ f) (a : Num Γ (fun x => (i x).val)) :
    Cut.Known.Names Γ (fun x => folder (f x) (d x) (i x)) := by
  have v := (Columns.digits (m := fun _ => 2) (j := i) h.body.size a).1
  apply View.make h.body.size
  apply Num.put
  apply (((v.mul h.body.size).liftFin _).add (Num.finIndex Γ _)).congr
  intro y
  simp [folder,address,Nat.mul_comm,Nat.add_comm]

def matrix {u : Round} {d : ℕ} (a : Solved u d) :=
  grid fun i j => Candidate.record (a.data i j)

theorem visible {a : ∀ x, Solved (f x) (d x)} (h : Round.Known Γ f)
    (w : Word Γ (fun x => matrix (a x))) : Index.Visible Γ (fun x => (a x).index) := by
  refine ⟨Mask.make (slots h) ?_,w⟩
  exact (Num.const _ 1).congr fun x => by simp [Solved.index,bit]

theorem start (h : Round.Known Γ f) :
    Word Γ (fun x => matrix (Solved.base (f x))) := by
  have p : Word Γ (fun x => Candidate.record (unitCell (f x).b)) :=
    Candidate.write (z := fun x => ⟨[],(1 : Maps (f x).b)⟩)
      ⟨PermList.empty _,Scan.Table.identity h.plan.width⟩
  apply Grid.make (slots h) (slots h)
  exact (p.liftFin _).liftFin _

theorem get_root (h : Round.Known Γ f) (r : Fin 2) :
    Num Γ (fun x => (root (f x) r).val) := by
  apply ((Num.const Γ r.val).mul h.body.size).congr
  intro y
  simp [root,Nat.mul_comm]

theorem read_final {a : ∀ x, Solved (f x) 0} (h : Round.Known Γ f)
    (w : Word Γ (fun x => matrix (a x))) :
    Truth Γ (fun x => iso (f x).toPairInput) := by
  have e := (visible (a := a) h w).data.get (x := fun i => root (f i) 1)
    (y := fun i => root (f i) 0) (get_root h 1) (get_root h 0)
  exact (Candidate.absent e).neg.iff fun _ => root_hit _

end GIE.Tables
