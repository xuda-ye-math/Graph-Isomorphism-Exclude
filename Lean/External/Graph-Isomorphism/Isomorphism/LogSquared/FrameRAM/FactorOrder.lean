module

public import Isomorphism.LogSquared.FrameRAM.FactorLabels

@[expose] public section

/-! # An equivalence from the computed order to any Wedderburn indexing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting
variable {p : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    {I : Type} [DecidableEq I] {K : I → Type} [∀ i, Field (K i)]
    {d : I → ℕ} [∀ i, NeZero (d i)] (e : R ≃+* ProductRing K d)

theorem bijective (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R] :
    Function.Bijective (label e p) := by
  constructor
  · intro i j he
    by_contra h
    have a := (sent (p := p) e i).symm.trans ((congrArg (fun z : Label R => e z.val) he).trans
      (sent (p := p) e j))
    have b := congrFun a i
    rw [Pi.single_eq_same,Pi.single_eq_of_ne h] at b
    exact one_ne_zero b
  · intro z
    let a := Center.up (F := ZMod p) z
    obtain ⟨i,hi⟩ := (Solvable.label_iff_single (centerIso e p).symm a.val).mp a.property
    refine ⟨i,?_⟩
    have hh : (centerIso e p) (Pi.single i 1) = a.val :=
      ((centerIso e p).symm_apply_eq.mp hi).symm
    exact Subtype.ext (congrArg (fun v : Subalgebra.center (ZMod p) R => v.val) hh)

variable {n : ℕ} [Finite R] [IsSemisimpleRing R] (b : Basis (Fin n) (ZMod p) R)

def order : Fin (values b).length ≃ I :=
  ((number b).symm.trans (Equiv.ofBijective (label e p) (bijective e p)).symm)

theorem ordered (j : Fin (values b).length) :
    e ((values b).get j).val = Pi.single (order e b j) 1 := by
  have h : label e p (order e b j) = (values b).get j :=
    (Equiv.ofBijective (label e p) (bijective e p)).apply_symm_apply _
  rw [← h,sent]

end Splitting

end GI.LogSquared.FrameRAM
end
