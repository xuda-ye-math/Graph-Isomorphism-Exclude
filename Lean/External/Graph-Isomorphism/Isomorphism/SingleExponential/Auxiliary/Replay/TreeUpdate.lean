module

public import Isomorphism.SingleExponential.Auxiliary.Replay.TreeWire

@[expose] public section

/-!
# Reading and extending the retained node list

Membership compares the full mask against the stored list. Inserting a
family of new masks tests the union and emits it in the same canonical
order, regardless of repetitions or earlier insertions.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} (p : α → Instance)

theorem inList (l : ∀ i, List (Finset (p i).X))
    (h : Cover.Roster Γ (fun i => board (p i)) l)
    (u : ∀ i, Finset (p i).X) (hu : Cover.Shown Γ (fun i => board (p i)) u) :
    Num Γ (fun i => bit (u i ∈ l i)) := by
  let n := fun i => (l i).length
  have eq := Cover.Shown.equal (Γ := Γ.bindFin n) (A := fun z => board (p z.1))
    (I := fun z => (l z.1).get z.2) (J := fun z => u z.1)
    (Archive.Visible.entries h) (hu.liftFin n)
  apply (bit_exists (q := fun i j => (l i).get j = u i) (Archive.Visible.count h) eq).congr
  intro i
  exact congrArg bit (propext List.mem_iff_get.symm)

variable (t : ∀ i, Forest.Tree (p i).X)

theorem contains (h : Word Γ (fun i => encode (p i) (t i)))
    (u : ∀ i, Finset (p i).X) (hu : Cover.Shown Γ (fun i => board (p i)) u) :
    Num Γ (fun i => bit (u i ∈ (t i).nodes)) :=
  (inList p _ (read p t h) u hu).congr fun i => congrArg bit (propext (member (p i) (t i) (u i)))

theorem extend (w : ∀ i, Forest.Tree (p i).X) (hs : Num Γ (fun i => (p i).degree))
    (hb : Num Γ (fun i => 2 ^ (p i).degree)) (h : Word Γ (fun i => encode (p i) (t i)))
    (l : ∀ i, List (Finset (p i).X)) (hl : Cover.Roster Γ (fun i => board (p i)) l)
    (eq : ∀ i, (w i).nodes = (t i).nodes ∪ (l i).toFinset) :
    Word Γ (fun i => encode (p i) (w i)) := by
  apply make p w hs hb
  intro β Δ e k he u hu
  have old := contains (p ∘ e) (fun i => t (e i)) (h.pull e k he) u hu
  have extra := inList (p ∘ e) (fun i => l (e i)) (Archive.Visible.pull hl e k he) u hu
  apply (bit_not (bit_and (bit_not old) (bit_not extra))).congr
  intro i
  rw [eq,Finset.mem_union,List.mem_toFinset,← not_or,not_not]

end GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire
