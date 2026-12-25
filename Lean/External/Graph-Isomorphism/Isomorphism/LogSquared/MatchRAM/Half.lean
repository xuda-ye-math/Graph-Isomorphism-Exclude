module

public import Isomorphism.LogSquared.MatchRAM.Run

@[expose] public section

/-! # Positive dimensions and the smaller symplectic array space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}

theorem dimension {n : ℕ} (z : Trial n) : 0 < z.val.m :=
  lt_of_lt_of_le (by decide) z.fits.1

theorem half_positive {n : ℕ} (z : Trial n) : 0 < z.val.m / 2 := by
  have h := z.fits.1
  omega

theorem half_space (w : Ready Γ a) (g : Given Γ (fun i => (j i).val)) :
    Space Γ (fun i => Format.ofTrial (j i))
      (fun i => (j i).val.m / 2 + (j i).val.m / 2) := by
  have s := space w.rows.count j g
  have q := First.Atom.Prime.divide g.dim (Num.const Γ 2)
  have e := q.add q
  refine ⟨s.field,e,Radix.bounded s.count (Binary.pow (Binary.ofNum s.field.table.count)
    (e.mul e)) ?_⟩
  intro i
  have h : (j i).val.m/2 + (j i).val.m/2 ≤ (j i).val.m := by omega
  exact Nat.pow_le_pow_right (Format.ofTrial (j i)).size_pos (Nat.mul_le_mul h h)

theorem trial_symplectic (w : Ready Γ a) (g : Given Γ (fun i => (j i).val)) :
    let b := fun i => Format.ofTrial (j i)
    let n := fun i => (j i).val.m/2
    CoordinateTable Γ b (fun i => n i+n i) (fun i => sp (b i) (n i))
      (fun i => symplecticMap (b i) (n i)) :=
  symplectic_table (half_space (j := j) w g) (First.Atom.Prime.divide g.dim (Num.const Γ 2))
    (fun i => half_positive (j i))

end GI.LogSquared.Wide.Wire.MatchPlay
end
