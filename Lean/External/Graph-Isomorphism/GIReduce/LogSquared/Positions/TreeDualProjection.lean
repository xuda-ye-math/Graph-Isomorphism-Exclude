module

public import GIReduce.LogSquared.Positions.TreeDualHigh

@[expose] public section

/-!
# Project to the actual old labels and bound their central kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function
variable {F V H X : Type} [Field F] [AddCommGroup V] [Module F V] [Group H] [Group X]
    (l : H →* X) (ψ : X →* (V ≃ₗ[F] V))
    {p r : ℕ}

def projected := ψ.comp l.range.subtype

theorem projected_center (h : ψ.ker ≤ center X) :
    (projected l ψ).ker ≤ center l.range := by
  intro x hx
  have hc : x.val ∈ center X := h hx
  exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp hc y.val)

theorem projected_size [Finite X] : Nat.card (projected l ψ).ker ≤ Nat.card ψ.ker := by
  let v (x : (projected l ψ).ker) : ψ.ker := ⟨x.val.val,x.property⟩
  exact Nat.card_le_card_of_injective v (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun a : ψ.ker => a.val) h)))

theorem projected_strip [Finite X] [Fact p.Prime] (a : Graded (projected l ψ) p)
    (h : ψ.ker ≤ center X) :
    Nonempty (Stripped a.τ.rangeRestrict p (Nat.card ψ.ker)) := by
  obtain ⟨d⟩ := Graded.stripped _ a (projected_center l ψ h)
  exact ⟨{ d with size := d.size.trans (projected_size l ψ) }⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

