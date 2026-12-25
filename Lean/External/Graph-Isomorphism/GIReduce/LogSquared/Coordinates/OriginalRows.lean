module

public import GIReduce.LogSquared.Coordinates.OrbitRows
public import GIReduce.LogSquared.Coordinates.LinearRead

@[expose] public section

/-! # Return from a linear presentation to the original group without changing row order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)
variable {K : Type} [Field K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)

open GI.LogSquared.Models
variable {H : Type} [Group H] (e : H ≃* T)

omit [DecidableEq E] [FiniteDimensional E X] in
theorem original (s : List J) (x : Dual E X) (b : ℕ) :
    TensorIndex.orbitRows (Q.comap (forgetName e J)) (renameGenerators e s) x b =
      TensorIndex.orbitRows Q s x b := by
  refine TensorIndex.originalOrder Q s x b (forgetName e J) _ ?_
  have h : (forgetName e J) ∘ (nameEquiv e J).symm.toMonoidHom = id := by
    funext j
    exact (nameEquiv e J).apply_symm_apply j
  rw [renameGenerators,List.map_map,h,List.map_id]

end Readout
end GI.LogSquared.Coordinates.Native
end
