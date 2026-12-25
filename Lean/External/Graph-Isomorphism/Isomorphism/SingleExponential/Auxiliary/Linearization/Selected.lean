module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Record

@[expose] public section

/-!
# The simultaneous generator list

When the two masks are projected from a common list, read both
original operators at the same position, retaining repetitions.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {G : α → Type} (q : ∀ i, List (G i))
    (a : ∀ i, G i → (k i).G × (k i).H)
    (e : ∀ i, (k i).f.gens = (q i).map fun g => (a i g).1)
    (b : ∀ i, (k i).g.gens = (q i).map fun g => (a i g).2)

include e in
theorem selected_count : Num Γ (fun i => (q i).length) :=
  h.left.count.congr fun i => (congrArg List.length (e i)).trans (List.length_map _)

include e in
theorem selected_left : Word (Γ.bindFin fun i => (q i).length)
    (fun z => vector (k z.1).left.op ((k z.1).A.action (a z.1 ((q z.1).get z.2)).1).val) := by
  let d := fun i => (q i).length
  have hl : Word Γ (fun i => matrix (k i).left.op
      ((q i).map fun g => ((k i).A.action (a i g).1).val)) := by
    apply h.left.gens.congr
    intro i
    change matrix (k i).left.op ((k i).f.gens.map fun g => ((k i).A.action g).val) = _
    rw [e i,List.map_map]
    rfl
  exact (h.left.read.target.endBasis.liftFin d).image (l := fun z => q z.1)
    (fun z g => ((k z.1).A.action (a z.1 g).1).val) (hl.liftFin d)
    Sigma.snd (Num.finIndex Γ d)

include b in
theorem selected_right : Word (Γ.bindFin fun i => (q i).length)
    (fun z => vector (k z.1).right.op ((k z.1).B.action (a z.1 ((q z.1).get z.2)).2).val) := by
  let d := fun i => (q i).length
  have hl : Word Γ (fun i => matrix (k i).right.op
      ((q i).map fun g => ((k i).B.action (a i g).2).val)) := by
    apply h.right.gens.congr
    intro i
    change matrix (k i).right.op ((k i).g.gens.map fun g => ((k i).B.action g).val) = _
    rw [b i,List.map_map]
    rfl
  exact (h.right.read.target.endBasis.liftFin d).image (l := fun z => q z.1)
    (fun z g => ((k z.1).B.action (a z.1 g).2).val) (hl.liftFin d)
    Sigma.snd (Num.finIndex Γ d)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
