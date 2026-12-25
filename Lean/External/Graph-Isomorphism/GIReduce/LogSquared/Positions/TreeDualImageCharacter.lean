module

public import GIReduce.LogSquared.Positions.TreeDualImageLayer

@[expose] public section

/-!
# Charge the discrepancy character only on the image of the old kernel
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
variable {F G K Q : Type} [Field F] [Group G] [Group K] [Group Q]
    (u : G →* (K →* Fˣ)) (v : K →* Q) (h : ∀ g, v.ker ≤ (u g).ker)

def descendedCharacter : G →* (K ⧸ v.ker →* Fˣ) :=
  MonoidHom.mk' (fun g => QuotientGroup.lift _ (u g) (h g)) fun x y => by
    apply MonoidHom.ext
    intro z
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective v.ker z
    change u (x*y) k = u x k * u y k
    rw [map_mul]
    rfl

theorem character_kernel : (descendedCharacter u v h).ker = u.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hx
    exact MonoidHom.ext fun k => DFunLike.congr_fun hx (QuotientGroup.mk' _ k)
  · intro hx
    apply MonoidHom.ext
    intro z
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective v.ker z
    exact DFunLike.congr_fun hx k

include h in
theorem character_index [Finite G] [Finite K] : u.ker.index ≤ Nat.card v.range := by
  rw [← character_kernel u v h,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivRange v).toEquiv]
  exact Discrepancy.index _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

