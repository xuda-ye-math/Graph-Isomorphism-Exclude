module

public import GIE.Hypergraph.Extraction

@[expose] public section

/-! # One uniform program with no equality-of-orders promise -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

variable {S : CoprimeSolver} {k : ℕ}

def first (S : CoprimeSolver) (q : Instance) :=
  (bijection q.1.n q.2.n).option.put (witness S q)

theorem read_same (S : CoprimeSolver) (q : Same) : first S q.sides = q.first S := by
  rw [first,same_witness]
  change (bijection q.n q.n).option.put _ = _
  rw [bijection_self]
  rfl

theorem optional (h : Service (k+1) S) : Routine k parameter input (first S) := by
  apply Routine.branch equalOrder same_order
  · have a := (cross_program h).pull equalPair
    have p := a.raise (e := fun i : Subtype equalOrder => parameter i.val)
      (fun i => max_le_max le_rfl (le_max_left i.val.1.n i.val.2.n))
    refine (p.pre (x := fun i : Subtype equalOrder => input i.val) ?_).congr ?_
    · intro α Γ f w
      exact w.congr fun i => congrArg input (sides_equalPair (f i)).symm
    · intro i
      exact (read_same S (equalPair i)).symm.trans (congrArg _ (sides_equalPair i))
  · apply Routine.poly
    intro α Γ f _
    apply (Word.bit Γ false).congr
    intro i
    change [false] = first S (f i).val
    rw [first,witness,dite_eq_right (f i).property]
    rfl

def output (S : CoprimeSolver) (q : Instance) :=
  (reply q.1.n q.2.n).put (answer S q)

theorem program (h : Service (k+3) S) : Routine k parameter input (output S) := by
  have a := ((self_program h).pull (@Prod.fst Side Side)).raise (e := parameter)
    (fun i => max_le_max le_rfl (le_max_left _ _))
  have b := ((self_program h).pull (@Prod.snd Side Side)).raise (e := parameter)
    (fun i => max_le_max le_rfl (le_max_right _ _))
  have g := (a.pre (x := input) (fun _ w => (readPair w).1)).concat
    (b.pre (x := input) (fun _ w => (readPair w).2))
  exact ((optional h).limit (show k+1 ≤ k+2 by omega)).concat g

end GIE.Hypergraph
