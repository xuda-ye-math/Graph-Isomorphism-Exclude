module

public import GIReduce.LogSquared.Coordinates.LinearRead

@[expose] public section

/-! # A natural matrix size in the linear branch -/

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

def linearAt (c : CoverFacts) (hn : 20 ≤ n)
    (e : Central SL(n,F) ≃* T) (w : CoverTable SL(n,F))
    (l : Dual (ZMod p) F) (hl : l 1 = 1) : Output Q := by
  match n with
  | 0 | 1 => omega
  | m+2 => exact linear hJ hi hd hp D c (by omega) e w l hl

end Readout

end GI.LogSquared.Coordinates.Native
end
