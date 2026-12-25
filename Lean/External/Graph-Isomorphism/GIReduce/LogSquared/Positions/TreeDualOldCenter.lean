module

public import GIReduce.LogSquared.Positions.TreeDualOld

@[expose] public section

/-!
# Centrality in the old joint group modulo its primary kernel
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
variable {I H P : Type} [Group H] [Group P] {b : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) b) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable {B : I → Type} [∀ i, Group (B i)]
    (v : ∀ i, H →* B i) (u : ∀ i, B i →* G i)
    (hv : ∀ i x, u i (v i x) = f i x)
local notation "N" => MonoidHom.ker (jointRead s f q)

variable [∀ i, Group.IsPerfect (s i).E]
include hv

theorem old_commutes (hu : ∀ i, Surjective (u i)) (hz : ∀ i, (u i).ker ≤ center (B i))
    (x y : R) (hy : y ∈ N) :
    oldRead s f q v x * oldRead s f q v y = oldRead s f q v y * oldRead s f q v x := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change q x.val * q y.val = q y.val * q x.val
    rw [((joint_iff s f q y).mp hy).1,one_mul,mul_one]
  obtain ⟨a,ha⟩ := kernel_at s f q v u hv y hy i
  exact (s i).lift_center (u i) (hu i) (hz i) (x := v i x.val)
    (by rw [hv]; exact (gate_iff s f x.val).mp x.property i) a ha

theorem old_center (hu : ∀ i, Surjective (u i)) (hz : ∀ i, (u i).ker ≤ center (B i)) :
    (N).map (QuotientGroup.mk' (oldRead s f q v).ker) ≤
      center (R ⧸ (oldRead s f q v).ker) := by
  rintro _ ⟨y,hy,rfl⟩
  apply mem_center_iff.mpr
  intro a
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (oldRead s f q v).ker a
  apply (QuotientGroup.quotientKerEquivRange (oldRead s f q v)).injective
  rw [map_mul,map_mul]
  exact Subtype.ext (old_commutes s f q v u hv hu hz x y hy)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

