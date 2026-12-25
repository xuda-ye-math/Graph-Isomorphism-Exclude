module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityCells

@[expose] public section

/-! # A rectangular chart built with the computed bases on all summands -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks.Motion
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, Algebra (ZMod p) (K i)] (d : I → ℕ) [∀ i, NeZero (d i)]
    (Z : Type) [AddCommGroup Z] [Module (ZMod p) Z] [Module (ProductRing K d) Z]
    (i : I)
attribute [local instance] tower
variable {n : ℕ} (b : Basis (Fin n) (ZMod p) Z)

def coord : corner K d Z i ≃ₗ[K i] (Fin (Blocks.Motion.count K d Z i) → K i) :=
  (native K d Z i b).equivFun

def arrays : Z →+ Rectangles K d Z where
  toFun z j := Matrix.of fun r t => (coord K d Z j b) (pick K d Z j t z) r
  map_zero' := by
    funext j
    ext r t
    simp
  map_add' x y := by
    funext j
    ext r t
    simp

theorem bijective [Fintype I] : Function.Bijective (arrays K d Z b) := by
  constructor
  · intro x y he
    apply (unpack_bijective K d Z).injective
    funext j t
    apply (coord K d Z j b).injective
    funext r
    exact congrArg (fun z : Rectangles K d Z => z j r t) he
  · intro x
    let m : Columns K d Z := fun j t => (coord K d Z j b).symm (fun r => x j r t)
    obtain ⟨z,hz⟩ := (unpack_bijective K d Z).surjective m
    refine ⟨z,?_⟩
    funext j
    ext r t
    change (coord K d Z j b) (unpack K d Z z j t) r = _
    rw [hz]
    exact congrFun ((coord K d Z j b).apply_symm_apply (fun l => x j l t)) r

theorem arrays_smul (a : ProductRing K d) (z : Z) :
    arrays K d Z b (a • z) i = arrays K d Z b z i * (a i).transpose := by
  ext r t
  change (coord K d Z i b) (pick K d Z i t (a • z)) r = _
  rw [pick_action,map_sum,Finset.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Multiplicity

end GI.LogSquared.FrameRAM
end
