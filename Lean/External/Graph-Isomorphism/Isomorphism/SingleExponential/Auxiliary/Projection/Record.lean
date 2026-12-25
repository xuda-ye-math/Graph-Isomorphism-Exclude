module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Matrices

@[expose] public section

/-!
# Reconstructing a projection record and its generated algebra

A record holds only spanning rows and corrected operator matrices.
The original ordered list and the labels at its positions never change.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board) {U : Submodule q.F q.V}

def saved (t : q.A.Record U q.l q.n) := Double.join (q.rows t.rows) (q.mats t.lifts.matrices)

theorem start_matrices :
    (q.A.start q.b q.l q.hl).lifts.matrices = q.operators := by
  simp only [Side.start,Side.Lifts.matrices,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro g _
  rw [Side.eval,show GI.Auxiliary.Projection.extend (1 : q.A.coeffˣ) = 1 from map_one _,mul_one]

end Board

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}

theorem saved_parts {U : ∀ i, Submodule (q i).F (q i).V}
    {t : ∀ i, (q i).A.Record (U i) (q i).l (q i).n}
    (hw : Word Γ (fun i => (q i).saved (t i))) :
    Word Γ (fun i => (q i).rows (t i).rows) ∧
    Word Γ (fun i => (q i).mats (t i).lifts.matrices) :=
  Double.read_join hw

namespace Visible

variable (h : Visible Γ q)
include h

theorem start : Word Γ (fun i => (q i).saved ((q i).A.start (q i).b (q i).l (q i).hl)) :=
  Double.join_word h.space.basis
    (h.l.congr fun i => congrArg (q i).mats (q i).start_matrices.symm)

variable {U : ∀ i, Submodule (q i).F (q i).V}
    (t : ∀ i, (q i).A.Record (U i) (q i).l (q i).n)
    (hw : Word Γ (fun i => (q i).saved (t i)))
include hw

theorem start_rows :
    Word Γ (fun i => (q i).mats ((t i).lifts.startRows (q i).a.2 (q i).b (t i).rows)) := by
  obtain ⟨hr,hm⟩ := saved_parts hw
  have u := h.left.kernel (fun i => (t i).rows) hr
  exact Elimination.append_rows u hm

theorem generated :
    Word Γ (fun i => (q i).mats ((t i).lifts.rows (q i).a.2 (q i).b (t i).rows)) :=
  BasisRAM.close h.space.endRing _ (h.start_rows t hw)

theorem algebra :
    Correction Γ (fun i => (q i).b) (fun i => ((t i).algebra (q i).b (q i).a.2).2) :=
  ⟨h.space,h.space.endBasis.embedded
    (fun i => (GI.Auxiliary.Projection.generated (q i).A.operators (U i)).toSubmodule)
    (fun i => (t i).lifts.rows (q i).a.2 (q i).b (t i).rows)
    (fun i => (t i).lifts.rows_span (q i).a.2 (q i).b (t i).rows (t i).span)
    (h.generated t hw)⟩

end Visible

namespace Test

variable {S : ∀ i, (q i).StageAt} {e : ∀ i, IndexedBasis (q i).F (S i).E}
    {y : ∀ i, (q i).V} (h : Test Γ q S e y) (t : ∀ i, (S i).Passes (y i) (q i).l)
    (ht : ∀ i, (q i).trial (S i) (e i) (y i) = Stage.Trial.pass (t i))

include h ht

theorem save (he : ∀ i, (e i).1 ≤ (q i).n * (q i).n) :
    Word Γ (fun i => (q i).saved ((t i).record (e i).2 (he i))) :=
  Double.join_word (h.other.cyclic _ h.input.source) (h.matrices t ht)

end Test

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
