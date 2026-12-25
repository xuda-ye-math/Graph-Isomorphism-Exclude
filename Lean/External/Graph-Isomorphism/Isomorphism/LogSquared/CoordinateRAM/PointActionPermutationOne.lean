module

public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.First.Scan.Permutations

@[expose] public section

/-! # Detect the identity permutation before choosing a lift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace SampleChart

theorem permutationOne {k : α → ℕ} (n : Num Γ k) (t : ∀ i, Perm (k i))
    (ht : Scan.Table Γ t) : Num Γ (fun i => bit (t i = 1)) := by
  have h : Scan.Table Γ (k := k) (fun _ => 1) := Scan.table n (Num.finIndex Γ k)
  exact (Affine.Principal.equal_num ht h).congr fun i =>
    congrArg bit (propext (Codec.permutation _).injective.eq_iff)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
