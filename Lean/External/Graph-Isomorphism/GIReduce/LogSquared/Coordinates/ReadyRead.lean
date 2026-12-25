module

public import GIReduce.LogSquared.Coordinates.DispatchRead

@[expose] public section

/-! # Use the same trial field, tag and comparison as the certificate -/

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

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] {u : List T}
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (D : Inputs Q)
    (c : CoverFacts) (main : GI.CFSG)

def ready {hu : ∀ x, x ∈ u} (a : Answer u.length) (h : Ready hu a)
    (hp : (a.1.val.p : K) ≠ 0) : Output Q := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := PowerCode.build a.1.val.p a.1.val.a
  exact select hJ hi hd D c main hu a.1.fits
    (PowerCode.elements a.1.val.p a.1.val.a) (PowerCode.size _ _) a.2 h.1.1 h.2.1 hp
    (constant _ _) (normalized _ _)

end Readout

end GI.LogSquared.Coordinates.Native
end
