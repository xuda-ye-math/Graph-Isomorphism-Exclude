module

public import Isomorphism.LogSquared.CoordinateRAM.IsometrySource
public import Isomorphism.LogSquared.CoordinateRAM.NaturalTests

@[expose] public section

/-! # Produce both matrix tables within the selected trial space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


namespace MatrixPlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open _root_.CFSG.Open
variable {B : α → Format} {m : α → ℕ} (s : Space Γ B m) (large : ∀ i, 20 ≤ m i)
include s large

theorem symplecticTable :
    let k := fun i => m i / 2
    CoordinateTable Γ B (fun i => k i + k i) (fun i => sp (B i) (k i))
      (fun i => symplecticMap (B i) (k i)) := by
  let k := fun i => m i / 2
  have a := First.Atom.Prime.divide s.dim (Num.const Γ 2)
  have d := a.add a
  apply symplectic_table _ a (fun i => by have := large i; omega)
  refine ⟨s.field,d,Radix.bounded s.count
    (Binary.pow (Binary.ofNum s.field.table.count) (d.mul d)) ?_⟩
  intro i
  have h : k i + k i ≤ m i := by unfold k; omega
  exact Nat.pow_le_pow_right (B i).size_pos (Nat.mul_le_mul h h)

theorem unitaryTable :
    let q := fun i => (B i).p ^ ((B i).a / 2)
    CoordinateTable Γ B m (fun i => su (B i) (m i) (q i))
      (fun i => unitaryMap (B i) (m i) (q i)) := by
  have a := First.Atom.Prime.divide s.field.degree (Num.const Γ 2)
  apply s.unitaryTable (fun i => by have := large i; omega)
  exact Radix.bounded s.field.count (Binary.pow (Binary.ofNum s.field.prime) a)
    (fun i => Nat.pow_le_pow_right (B i).prime.out.pos (Nat.div_le_self _ _))

end MatrixPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
