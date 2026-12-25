module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Motion
public import Isomorphism.SingleExponential.Auxiliary.Radical.Shift
public import Isomorphism.SingleExponential.Auxiliary.Radical.Target

@[expose] public section

/-!
# Source, target and translation term of the affine layer

The source is the negative shift. Subtract the same shift from
the adjusted target class, and translate each motion by its
action on the shift and its defect.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

section

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {x y : ∀ i, V i}

theorem add_vector (hp : Num Γ p)
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => vector (b i) (x i + y i)) :=
  (Elimination.sub_row hp hx (Elimination.neg_row hp hy)).congr fun i =>
    congrArg (vector (b i)) (sub_neg_eq_add (x i) (y i))

end

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j) (good : ∀ i, (k i).claim (r i) (j i+1))
include hj

theorem negative : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    (-(k i).shiftAt (r i) (j i))) :=
  Elimination.neg_row h.current.prime (h.shiftAt hj)

theorem movedTarget (t : ∀ i, ((k i).stage (r i) (j i)).Target)
    (ht : Word Γ (fun i => vector ((k i).current (r i)) (t i).u.val)) :
    Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
      ((t i).moved ((k i).shiftAt (r i) (j i)))) := by
  have hv := (h.upper hj).back (fun _ => Subtype.val_injective)
    (fun i => (t i).value) (Elimination.sub_row h.current.prime ht h.current.one)
  exact Elimination.sub_row h.current.prime ((h.cls hj).apply _ hv) (h.shiftAt hj)

theorem moved : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    (((k i).adjusted (r i) (j i) (good i)).moved ((k i).shiftAt (r i) (j i)))) :=
  h.movedTarget hj (fun i => (k i).adjusted (r i) (j i) (good i)) (h.adjusted hj good)

variable (g : ∀ i, ((k i).stage (r i) (j i)).motions)
    (hp : Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).P (g i)).val))
    (hb : Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).B (g i)).val))
include hp hb

theorem motionShift : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    (((k i).stage (r i) (j i)).shifted (g i) ((k i).shiftAt (r i) (j i)))) := by
  have hm := (h.motionMap hj g hp hb).apply _ (h.shiftAt hj)
  have add := add_vector h.current.prime hm (h.offset hj g hp hb)
  exact Elimination.sub_row h.current.prime add (h.shiftAt hj)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
