module

public import Isomorphism.SingleExponential.Subset.Merge

@[expose] public section

/-!
# Three ordered subset coordinates

Every cache index used by the two products belongs to the complete
power set. Thus the reconstructed grids give the precise child
answers, including their generator and representative order.
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

namespace Mode

variable (a : Mode)

abbrev masks := subsets a.ρ a.d a.gens a.top
abbrev run (c : Matrix a) := (a.masks.run c).run a.solve

theorem product {Y : Type} {σ : RightAction a.G Y} (T : Solver σ)
    (c : Cells a.G (Finset a.X × Y)) :
    ((a.masks.prod T (allSets a.d) (allSets_mem a.d)).run c).run a.solve =
      a.run (fun i j => (T.run (fun s t => c (i,s) (j,t))).run a.solve) := by
  change ((saveAll (T.innerPlan c) (allSets a.d)).bind a.masks.run).run a.solve = _
  rw [Query.run_bind]
  apply congrArg a.run
  funext i j
  exact read_cell _ _ _ _ _ (allSets_mem a.d i) (allSets_mem a.d j)

def inner (i j p q : Finset a.X) : Matrix a :=
  fun r s => a.cells (i,p,r) (j,q,s)

def middle (i j : Finset a.X) : Matrix a :=
  fun p q => a.run (a.inner i j p q)

def outer : Matrix a := fun i j => a.run (a.middle i j)

theorem ordered :
    ((tripleSolver a.ρ a.d a.gens a.top).run a.cells).run a.solve = a.run a.outer := by
  rw [tripleSolver,product]
  apply congrArg a.run
  funext i j
  exact a.product a.masks (fun s t => a.cells (i,s) (j,t))

end Mode

variable {α : Type} {Γ : Context α} {a : α → Mode}

namespace Display

variable (h : Display Γ a)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Display Δ (a ∘ e) where
  toInput := h.toInput.pull e k he
  entries f r hf := h.entries (e ∘ f) (r ∘ k)
    (fun j i => (hf (k j) i).trans (he j (f i)))

theorem middle {I J : ∀ i, Finset (a i).X}
    (u : Shown Γ (chart ∘ a) I) (v : Shown Γ (chart ∘ a) J) :
    Available Γ a (fun i => (a i).middle (I i) (J i)) := by
  intro β Δ e k he P Q p q
  have h' := h.pull (Δ := Δ) e k he
  refine h'.toInput.solve
    (c := fun i => (a (e i)).inner (I (e i)) (J (e i)) (P i) (Q i)) ?_
  intro γ Θ f r hf R S s t
  exact h'.entries (Δ := Θ) f r hf (fun j => I (e (f j))) (fun j => J (e (f j)))
    (fun j => P (f j)) (fun j => Q (f j)) R S ((u.pull e k he).pull f r hf)
    ((v.pull e k he).pull f r hf) (p.pull f r hf) (q.pull f r hf) s t

theorem outer : Available Γ a (fun i => (a i).outer) := by
  intro β Δ e k he I J u v
  have h' := h.pull (Δ := Δ) e k he
  exact h'.toInput.solve (h'.middle (I := I) (J := J) u v)

end Display

theorem answer (h : Display Γ a) : Word Γ (fun i => (a i).reply) :=
  Returned.congr (h.toInput.solve h.outer) (fun i => (a i).ordered.symm)

end GI.RAM.SingleExponential.Subset
