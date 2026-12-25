module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Trial

@[expose] public section

/-!
# The exact ordered matrices after a successful test

Recover each selected unit at its original index. Multiply the
corresponding corrected matrix on the right by the inverse shift.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board) (S : q.StageAt) (e : IndexedBasis q.F S.E) (y : q.V)
    (t : S.Passes y q.l) (ht : q.trial S e y = Stage.Trial.pass t)
include ht

theorem size : t.lifts.matrices.length = q.l.length :=
  choice_length (passes q.d q.b q.a.2 e.2 y q.l q.hl t ht).2

theorem chosen (j : Fin t.lifts.matrices.length) :
    let g := q.l.get (j.cast (q.size S e y t ht))
    ∃ u, q.test S e y g = some u ∧ corrected (A := q.A) t.unit g u = t.lifts.matrices.get j :=
  Option.map_eq_some_iff.mp (choice_at (passes q.d q.b q.a.2 e.2 y q.l q.hl t ht).2 j)

end Board

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    {S : ∀ i, (q i).StageAt} {e : ∀ i, IndexedBasis (q i).F (S i).E}
    {y : ∀ i, (q i).V} (h : Test Γ q S e y)
    (t : ∀ i, (S i).Passes (y i) (q i).l)
    (ht : ∀ i, (q i).trial (S i) (e i) (y i) = Stage.Trial.pass (t i))

include h ht

theorem shifted :
    Word Γ (fun i => (q i).op
      ((((q i).A.matrix (1,(t i).unit))⁻¹).val)) := by
  have a := h.input.left
  have e := a.includeValue (fun i => (t i).unit.val) (h.shift t ht)
  apply BasisRAM.inverse h.input.space.endRing (fun i => (q i).A.matrix (1,(t i).unit))
  exact e.congr fun i => by rw [Side.correction]; rfl

theorem at_matrix (j : ∀ i, Fin (t i).lifts.matrices.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).op ((t i).lifts.matrices.get (j i))) := by
  let r := fun i => (j i).cast ((q i).size (S i) (e i) (y i) (t i) (ht i))
  let g := fun i => (q i).l.get (r i)
  choose u hu he using fun i =>
    (q i).chosen (S i) (e i) (y i) (t i) (ht i) (j i)
  have w := value (h.at_index r hj) u hu
  have m := h.input.left.corrected (A := fun i => (q i).A) g (h.input.get r hj) u w
  exact (h.input.space.endRing.mul _ _ m (h.shifted t ht)).congr fun i =>
    congrArg (q i).op (he i)

theorem matrices : Word Γ (fun i => (q i).mats (t i).lifts.matrices) := by
  let k := fun i => (t i).lifts.matrices.length
  have hk : Num Γ k := h.input.count.congr fun i =>
    ((q i).size (S i) (e i) (y i) (t i) (ht i)).symm
  exact list_rows (b := fun i => rowEndBasis (q i).b) (r := fun i => (t i).lifts.matrices) hk
    ((h.liftFin k).at_matrix (fun z => t z.1) (fun z => ht z.1) Sigma.snd (Num.finIndex Γ k))

end Test

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
