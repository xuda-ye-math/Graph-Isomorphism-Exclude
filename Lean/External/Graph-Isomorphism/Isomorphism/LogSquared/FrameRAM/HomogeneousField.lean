module

public import Isomorphism.LogSquared.FrameRAM.DifferenceRank
public import Isomorphism.SingleExponential.Auxiliary.Basis.Output
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Product

@[expose] public section

/-! # Read the extra prime coordinate of a homogeneous difference -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Double.Base

namespace Homogeneous
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]

theorem ground (hp : Num Γ p) : Nonunit.Visible Γ (fun i => prime (p i)) :=
  Nonunit.of_table _ hp (Num.const Γ 1)
    ((Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (prime_table (p := p i)).symm)

theorem coefficient {x : ∀ i, ZMod (p i)}
    (h : Word Γ (fun i => vector (prime (p i)) (x i))) : Coeff Γ x := by
  let j := fun i => (⟨0,by simp [BasisRAM.axes,Coordinates.fromBasis]⟩ :
    Fin (BasisRAM.axes (prime (p i))).tests.length)
  apply (Elimination.value_at h (j := j) (Num.const Γ 0)).num.congr
  intro i
  simp only [j,BasisRAM.axes,Coordinates.fromBasis,List.get_eq_getElem,List.getElem_map,
    List.getElem_finRange,Basis.coord_apply,prime,Basis.singleton_repr]

end Homogeneous

end GI.LogSquared.FrameRAM
end
