module

public import Isomorphism.LogSquared.FrameRAM.LabelMatch
public import GIReduce.Bound.Ordinary.Matching.Square
public import GITheory.Auxiliary.SingleExponential.Central.Rule
public import GIReduce.Algebra.Finite.Transport.Solvable

@[expose] public section

/-! # The passive comparison is a binary diagonal on the original paired subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding

namespace Tail
variable {S : Type} [Group S] {n m : ℕ} (u : S →* Perm n) (hu : Function.Injective u)
    (ψ : S →* Perm m) (hs : Group.IsSolvable ψ.range)
    (c : GeneratorCoset (S × S))

abbrev space (m : ℕ) := Fin (m*m) → ZMod 2
abbrev matrix := permutation (grid ψ) (ZMod 2)

def flag (m : ℕ) : space m := fun x => if marked m x then 1 else 0

theorem fixed (g : S × S) :
    (matrix ψ).act g (flag m) = flag m ↔ ψ g.1 = ψ g.2 := by
  have h (i j : Fin (m*m)) : flag m i = flag m j ↔ marked m i = marked m j := by
    unfold flag
    cases marked m i <;> cases marked m j <;> simp
  change (fun i => flag m ((grid ψ).act i g⁻¹)) = flag m ↔ _
  rw [funext_iff]
  simp only [h]
  rw [show (∀ i, marked m ((grid ψ).act i g⁻¹) = marked m i) ↔
      ∀ i, marked m i = marked m ((grid ψ).act i g⁻¹) from forall_congr' fun _ => eq_comm,
    matching_iff,Prod.fst_inv,Prod.snd_inv,map_inv,map_inv,inv_inj]

theorem forward (g : S × S) (i : Fin (m*m)) :
    (grid ψ).act i g⁻¹ = finProdFinEquiv
      (ψ g.1 (finProdFinEquiv.symm i).1,ψ g.2 (finProdFinEquiv.symm i).2) := by
  change finProdFinEquiv ((ψ g.1⁻¹)⁻¹ _,(ψ g.2⁻¹)⁻¹ _) = _
  rw [map_inv,map_inv,inv_inv,inv_inv]

include hs in
theorem soluble : Group.IsSolvable
    ((matrix ψ).comap (listGroup c.generators).subtype).left.range := by
  let _ := hs
  let f := ψ.rangeRestrict.prodMap ψ.rangeRestrict
  have hf : Group.IsSolvable f.range := inferInstance
  apply solvable_range_via f (listGroup c.generators).subtype _ hf
  intro x hx
  have h₁ : ψ x.val.1 = 1 := congrArg (fun g => (g.1 : ψ.range).val) hx
  have h₂ : ψ x.val.2 = 1 := congrArg (fun g => (g.2 : ψ.range).val) hx
  rw [LinearRight.left_eq_one]
  intro v
  funext i
  change v ((grid ψ).act i x.val⁻¹) = v i
  rw [forward,h₁,h₂]
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
