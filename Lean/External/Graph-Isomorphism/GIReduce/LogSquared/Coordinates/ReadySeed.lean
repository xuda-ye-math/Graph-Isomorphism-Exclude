module

public import GIReduce.LogSquared.Coordinates.PickSeed
public import GIReduce.LogSquared.Coordinates.ReadyRead

@[expose] public section

/-! # Identify the seed of an accepted linear answer -/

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

def readySeed {hu : ∀ x, x ∈ u} (a : Answer u.length) (h : Ready hu a) : Dual E X := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := PowerCode.build a.1.val.p a.1.val.a
  exact pickSeed hJ D c hu a.1.fits
    (PowerCode.elements a.1.val.p a.1.val.a) (PowerCode.size _ _) a.2 h.2.1 (constant _ _)

theorem ready_seed {hu : ∀ x, x ∈ u} (a : Answer u.length) (h : Ready hu a)
    (hp : (a.1.val.p : K) ≠ 0) (tag : a.2 = .sl) :
    TensorIndex.FromSeed Q D.generators (readySeed hJ D c a h) ((finrank E X)^42)
      (ready hJ hi hd D c main a h hp).val := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := PowerCode.build a.1.val.p a.1.val.a
  exact pick_seed hJ hi hd D c main hu a.1.fits
    (PowerCode.elements a.1.val.p a.1.val.a) (PowerCode.size _ _) a.2 h.1.1 h.2.1 hp
    (constant _ _) (normalized _ _) tag

end Readout
end GI.LogSquared.Coordinates.Native
end
