module

public import GIReduce.LogSquared.Coordinates.PlaneFrame

@[expose] public section

/-! # The recursive schedule starts with the indicated batch and advances four planes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

namespace Stage
variable [DecidableEq F] [Finite F] (S : Stage A)

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (l : Dual (ZMod p) F)
    (r : List (F × F)) (ρ : ProjectiveRight K (omegaGroup (quadratic A)) M)

def batch (h : 20 ≤ S.dim) :=
  Polar.batch l r (S.frame h) (S.counted h) S.regular (S.three h).regular h (S.fourth h)
    (ρ.comap S.back)

def batches (k : ℕ) (hk : S.dim ≤ k) :=
  (S.schedule k hk).rows l r (ρ.comap S.back)

theorem batches_length (k : ℕ) (hk : S.dim ≤ k) :
    (S.batches l r ρ k hk).length = (S.dim - 12) / 8 :=
  TensorIndex.polarCount _ _ _ _

theorem batches_next (h : 20 ≤ S.dim) (k : ℕ) (hk : S.dim ≤ k+1)
    (ht : (S.four h).dim ≤ k) :
    S.batches l r ρ (k+1) hk = S.batch l r ρ h :: (S.four h).batches l r ρ k ht := by
  rw [batches,continuation S h]
  rfl

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
