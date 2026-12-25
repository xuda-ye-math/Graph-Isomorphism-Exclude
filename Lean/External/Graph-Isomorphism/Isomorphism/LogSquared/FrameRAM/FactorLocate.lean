module

public import Isomorphism.LogSquared.FrameRAM.FactorScan

@[expose] public section

/-! # Locate a primitive central projector by its prime coordinates -/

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
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {R : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, Finite (R i)] [∀ i, IsSemisimpleRing (R i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (R i)}
    (h : Nonunit.Visible Γ b) {j : ∀ i, Index (b i)} (hj : Num Γ (fun i => (j i).val))

include h in
theorem indexOfTag (ht : Word Γ (fun i => vector (b i) (tag (b i) (j i)))) :
    Num Γ (fun i => (j i).val) := by
  let m := fun i => (values (b i)).length
  have e := Inspect.equal (Γ := Γ.bindFin m) (fun z => axes (b z.1))
    (fun z => tag (b z.1) z.2) (fun z => tag (b z.1) (j z.1))
    (readTag (h.liftFin m) (j := Sigma.snd) (Num.finIndex Γ m)) (ht.liftFin m)
  refine firstFin (p := fun i k => tag (b i) k = tag (b i) (j i)) (size h) e j
    (fun _ => rfl) ?_
  intro i k lt eq
  exact Nat.ne_of_lt lt (congrArg Fin.val
    (List.nodup_iff_injective_get.mp (nodup (b i)) (Subtype.ext eq)))

end Splitting

end GI.LogSquared.FrameRAM
end
