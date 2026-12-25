module

public import GIReduce.LogSquared.Coordinates.MatrixRead

@[expose] public section

/-! # Natural slot orders for both matrix-cover types -/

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
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)
variable [Finite T] [IsSimpleGroup T]

variable {r : ℕ} [CharP F p]

def symplectic (c : CoverFacts) (main : GI.CFSG) (s : CoverTable F)
    (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (e : Central (StatedSp n F) ≃* T) (w : CoverTable (StatedSp n F)) : Output Q := by
  have hq : 0 < p^r := pow_pos (Fact.out (p := p.Prime)).pos r
  have hc : Nat.card F ≤ (p^r)^2 := by rw [hF,sq]; exact Nat.le_mul_of_pos_right _ hq
  exact viaMatrix hJ hi hd hp D main (c.sp hF hr (by omega)) (c.sp_ladder hF hr hn) hq
    (by omega) (finSumFinEquiv.trans (finCongr (by omega))) hc e w s

def unitary (c : CoverFacts) (main : GI.CFSG) (s : CoverTable F)
    (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 20 ≤ n)
    (e : Central (StatedSU n (p^r) F) ≃* T) (w : CoverTable (StatedSU n (p^r) F)) :
    Output Q := by
  have flag := Twist.Data.Unitary.ladder (fun j hj => c.su (n := j) hF hr hj) hF hr
    (show 16 ≤ n by omega)
  exact viaMatrix hJ hi hd hp D main (c.su hF hr (by omega)) ⟨_,by decide,flag⟩
    (pow_pos (Fact.out (p := p.Prime)).pos r) hn (Equiv.refl _) hF.le e w s

end Readout

end GI.LogSquared.Coordinates.Native
end
