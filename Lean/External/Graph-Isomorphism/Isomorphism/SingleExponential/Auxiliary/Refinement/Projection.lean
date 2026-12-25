module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.View
public import Isomorphism.SingleExponential.Auxiliary.Radical.Obstruction
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring
public import GIReduce.Auxiliary.SingleExponential.Refinement.Obstruction

@[expose] public section

/-!
# Testing an image through the fixed linear readout

The images of the displayed coefficient basis remain independent.
Their columns therefore give both the new algebra and all data
needed to test its radical.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.RefinementRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Refinement BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {O W : α → Type} [∀ i, Ring (O i)] [∀ i, Algebra (ZMod (p i)) (O i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]

variable {G : α → Type} [∀ i, Group (G i)]
    {P : ∀ i, Family (ZMod (p i)) (G i) (O i)}
    {w : ∀ i, IndexedBasis (ZMod (p i)) (W i)}
    {d : ∀ i, Offset (P i) (W i)} {a : ∀ i, IndexedBasis (ZMod (p i)) (P i).coeff}

structure Projection (Γ : Formula.Context α) (w : ∀ i, IndexedBasis (ZMod (p i)) (W i))
    (d : ∀ i, Offset (P i) (W i)) (a : ∀ i, IndexedBasis (ZMod (p i)) (P i).coeff) : Prop where
  ring : Nonunit.Visible Γ (fun i => (w i).2)
  map : Map Γ (fun i => (d i).basis (a i)) (fun i => (w i).2)
    (fun i => (d i).map.algebra.range.val.toLinearMap)
  unit : Word Γ (fun i => vector (w i).2 (d i).factor.val)

namespace Projection

theorem of_map {b : ∀ i, IndexedBasis (ZMod (p i)) (O i)}
    {f : ∀ i, O i →ₗ[ZMod (p i)] W i}
    (ring : Nonunit.Visible Γ (fun i => (w i).2))
    (read : Map Γ (fun i => (b i).2) (fun i => (w i).2) f)
    (e : ∀ i, (d i).map.read = f i)
    (m : Map Γ (fun i => (a i).2) (fun i => (b i).2)
      (fun i => (P i).coeff.val.toLinearMap))
    (v : Word Γ (fun i => vector (w i).2 (d i).factor.val)) :
    Projection Γ w d a := by
  have y := m.thenMap read
  refine ⟨ring,⟨⟨ring.prime,m.source.size⟩,read.target,y.images.congr ?_⟩,v⟩
  intro i
  rw [columns_eq,columns_eq,← e i]
  rfl

variable (h : Projection Γ w d a)
include h

theorem algebra : Nonunit.Visible Γ (fun i => (d i).basis (a i)) :=
  BasisRAM.restricted h.ring (fun i => (d i).map.algebra.range.val)
    (fun _ => Subtype.val_injective) h.map

variable [∀ i, Finite (W i)] [∀ i, IsSemisimpleRing (W i)]

open HistoryRAM

theorem bad :
    Num Γ (fun i => bit ((d i).fails (a i) (w i) (Double.Base.prime (p i)))) := by
  have m := RadicalTest.nonzero h.map.source (BasisRAM.Residue.radical h.algebra)
  exact m.congr fun i => congrArg bit (propext (RadicalTest.bad_iff
    (w i).2 ((d i).basis (a i))).symm)

theorem rows (o : ∀ i, (d i).Rows (w i))
    (e : ∀ i, (d i).test (a i) (w i) (Double.Base.prime (p i)) = .bad (o i)) :
    Word Γ (fun i => matrix (w i).2 (o i).list) :=
  RadicalTest.rows (C := fun i => (d i).map.algebra.range) h.ring h.algebra h.map o e

end Projection

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
