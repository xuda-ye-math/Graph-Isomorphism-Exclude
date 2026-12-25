module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformRead
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformBoard
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformSelect

@[expose] public section

/-!
# Selecting a strict comparison or a board of moving cells
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block


variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem moving (h : Given Γ a) (f : ∀ i, ¬ (a i).Full) :
    Board.Visible Γ (fun i => (a i).q) (fun i => (a i).board (f i)) := by
  refine ⟨(deckDisplay h).shown, ?_⟩
  intro β Δ e inc j k hj hk
  have v := h.weaken inc
  have m := (deckDisplay (a := a ∘ e) v).shown.movement v.degree
    (fun i => (a (e i)).q.gens) (fun i => (a (e i)).q.top)
    v.labels (fun i => (a (e i)).trans) j k hj hk
  have u : Seen Δ (fun i => (a (e i)).atRow (j i)) := ⟨v, hj⟩
  refine ⟨m.1, ?_⟩
  exact u.read (fun i => (a (e i)).offset (j i) (k i)) m.1
    (fun _ => MonoidHom.id _) (fun _ => Function.injective_id)
    (fun i => ((a (e i)).datum (j i) (k i)).l)
    (fun i => ((a (e i)).datum (j i) (k i)).top) m.2

theorem stationary (h : Given Γ a) (f : ∀ i, ¬ (a i).Full)
    (t : ∀ i, ¬ 2 ≤ (a i).deck.size) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => .fixed ((a i).fixed (t i) (f i))) := by
  have u : Seen Γ (fun i => (a i).baseRow) := ⟨h, Num.const _ 0⟩
  refine PathAnswer.Physical.fixed _ ?_
  exact u.read (fun _ => 1) u.one (fun i => (a i).includeAll (t i))
    (fun _ _ _ he => congrArg Subtype.val he)
    (fun i => (a i).q.gens) (fun i => (a i).q.top) h.labels

theorem reduce (h : Given Γ a) (f : ∀ i, ¬ (a i).Full) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => (a i).reduce (f i)) := by
  let P := fun i => 2 ≤ (a i).deck.size
  have ht : Num Γ (fun i => bit (P i)) :=
    ((Num.const _ 2).iteLe (deckDisplay h).size (Num.const _ 1) (Num.const _ 0)).congr
      fun i => by by_cases e : P i <;> simp [bit, show (2 ≤ (a i).deck.size) = P i from rfl,e]
  apply PathAnswer.Physical.branch P ht
  · let g := @Subtype.val α P
    have d := moving (Γ := Γ.reindex g) (a := a ∘ g)
      (h.weaken (e := g) ⟨id, fun _ _ => rfl⟩) (fun i => f (g i))
    exact (PathAnswer.Physical.board (m := fun i => (a (g i)).m)
      (fun i => (a (g i)).board (f (g i)))
      (fun i => (a (g i)).price (f (g i)) i.property) d).congr
      fun i => by rw [Task.reduce, dite_eq_left i.property]
  · let g := @Subtype.val α (fun i => ¬P i)
    exact (stationary (Γ := Γ.reindex g) (a := a ∘ g)
      (h.weaken (e := g) ⟨id, fun _ _ => rfl⟩) (fun i => f (g i))
      (fun i => i.property)).congr fun i => by rw [Task.reduce, dite_eq_right i.property]; rfl

theorem physical (h : Given Γ a) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => (a i).run) := by
  let P := fun i => (a i).Full
  apply PathAnswer.Physical.branch P (fullBit h)
  · let g := @Subtype.val α P
    exact (selected (Γ := Γ.reindex g) (a := a ∘ g)
      (h.weaken (e := g) ⟨id, fun _ _ => rfl⟩) (fun i => i.property)).congr
      fun i => (dite_eq_left i.property).symm
  · let g := @Subtype.val α (fun i => ¬P i)
    exact (reduce (Γ := Γ.reindex g) (a := a ∘ g)
      (h.weaken (e := g) ⟨id, fun _ _ => rfl⟩) (fun i => i.property)).congr
      fun i => (dite_eq_right i.property).symm

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
