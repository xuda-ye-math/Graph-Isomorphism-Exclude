module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.View
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Physical changes of side

A right shift replaces the target by a right translate using its
inverse. A left shift acts on the left without inversion. The
corresponding residue factor is always prepended.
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

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

variable (v : Static Γ B) (h : Current Γ l s)
include v h

theorem Current.onRight (d : ∀ i, (s i).RightSide)
    (a : ∀ i, IndexedBasis (ZMod (p i)) (d i).next.coeff)
    (out : Components.Shrunk Γ (fun i => (B i).ambient) l d a) :
    Current Γ l (fun i => (s i).cutRight (d i) (a i)) := by
  have inv := BasisRAM.inverse v.algebra (fun i => (d i).shift) out.shift
  have target := v.algebra.mul (fun i => (s i).y.val)
    (fun i => ((d i).shift⁻¹).val) h.target inv
  have shift := v.read.apply (fun i => (d i).shift.val) out.shift
  have factor := v.residue.mul (fun i => (B i).read (d i).shift.val)
    (fun i => (s i).link.right.factor.val) shift h.right
  refine ⟨out.basis,h.second,target,out.lifts,h.rLifts,factor.congr ?_,h.left⟩
  intro i
  rw [← (s i).right]
  rfl

theorem Current.onLeft (d : ∀ i, (s i).LeftSide)
    (b : ∀ i, IndexedBasis (ZMod (p i)) (d i).next.coeff)
    (out : Components.Shrunk Γ (fun i => (B i).ambient) l d b) :
    Current Γ l (fun i => (s i).cutLeft (d i) (b i)) := by
  have target := v.algebra.mul (fun i => (d i).shift.val)
    (fun i => (s i).y.val) out.shift h.target
  have shift := v.read.apply (fun i => (d i).shift.val) out.shift
  have factor := v.residue.mul (fun i => (B i).read (d i).shift.val)
    (fun i => (s i).link.left.factor.val) shift h.left
  refine ⟨h.first,out.basis,target,h.pLifts,out.lifts,h.right,factor.congr ?_⟩
  intro i
  rw [← (s i).left]
  rfl

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
