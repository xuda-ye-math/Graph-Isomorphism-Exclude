module

public import GIReduce.LogSquared.Positions.TreeBatch

@[expose] public section

/-!
# Right transport between centers and the cyclic image of a block stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]

structure Centers (F H I : Type) [Field F] [Group H] where
  W : RightAction H I
  K : I → Type
  [field : ∀ i, Field (K i)]
  [algebra : ∀ i, Algebra F (K i)]
  [finite : ∀ i, Finite (K i)]
  arrow : ∀ i j g, W.act i g = j → (K i ≃ₐ[F] K j)
  compose : ∀ i j k g h (hg : W.act i g = j) (hh : W.act j h = k),
    arrow i k (g*h) (by rw [W.act_mul,hg,hh]) =
      (arrow i j g hg).trans (arrow j k h hh)
  one : ∀ i, arrow i i 1 (W.act_one i) = AlgEquiv.refl

attribute [instance] Centers.field Centers.algebra Centers.finite

variable (D : Centers F H I) (i j : I)

abbrev Iso := D.K i ≃ₐ[F] D.K j

def stabilizerMap : D.W.stabilizer i →* Iso D i i where
  toFun g := D.arrow i i g.val⁻¹ ((D.W.act_eq_iff i i _).mp g.property)
  map_one' := by
    simp only [Subgroup.coe_one,inv_one,D.one]
    rfl
  map_mul' g h := by
    simp only [Subgroup.coe_mul,mul_inv_rev]
    exact D.compose i i i h.val⁻¹ g.val⁻¹ ((D.W.act_eq_iff i i _).mp h.property)
      ((D.W.act_eq_iff i i _).mp g.property)

theorem cyclic_size {b : ℕ} (hb : Periods H b) :
    Nat.card (stabilizerMap D i).range ≤ b := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (stabilizerMap D i).range)
  obtain ⟨g,rfl⟩ := (stabilizerMap D i).rangeRestrict_surjective x
  obtain ⟨n,hn,hl,he⟩ := hb g.val
  have hg : g^n = 1 := Subtype.ext he
  rw [← hx]
  exact (Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one
    (by rw [← map_pow,hg,map_one]))).trans hl

end Blocks

end Mixed
end GI.LogSquared.Positions
end

