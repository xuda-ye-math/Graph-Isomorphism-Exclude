module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Kernel

@[expose] public section

/-!
# The expanded side as the inverse image of the selected panel

A simultaneous lift on each class is sufficient after reading the
selected main actions. Equality of the two panel readings and of the
top leaves a discrepancy in the expanded kernel.
-/

namespace GI.Faithful.Linked.Presented.Classes

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Classes S)

theorem expanded_iff (g : x.P.hull) :
    g ∈ S.expanded ↔ ∃ w : D.joined.P.hull,
      D.panel.top w = x.P.read g ∧ D.panel.action w = D.cuts.panel.action g := by
  constructor
  · rintro ⟨a,y,hy,rfl⟩
    obtain ⟨w,hw⟩ := D.action_lift y hy
    refine ⟨w.val * D.joined.P.lift a,?_,?_⟩
    · change D.joined.P.read _ = _
      rw [map_mul,map_mul,show D.joined.P.read w.val = 1 from w.property,
        show x.P.read y.val = 1 from y.property]
      rfl
    rw [map_mul,map_mul,hw]
    rfl
  rintro ⟨w,ht,hw⟩
  change x.P.read (D.includeHull w) = x.P.read g at ht
  change D.cuts.action (D.includeHull w) = D.cuts.action g at hw
  let y : x.P.read.ker := ⟨g * (D.includeHull w)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ht,mul_inv_cancel]⟩
  have hy : D.cuts.action y.val = 1 := by
    change D.cuts.action (g * (D.includeHull w)⁻¹) = 1
    rw [map_mul,map_inv,hw,mul_inv_cancel]
  have he := (S.expanded_iff y).mpr (D.kernel_compatible y hy)
  have hm := S.expanded.mul_mem he (D.expanded w)
  change g * (D.includeHull w)⁻¹ * D.includeHull w ∈ S.expanded at hm
  rwa [inv_mul_cancel_right] at hm

end GI.Faithful.Linked.Presented.Classes
