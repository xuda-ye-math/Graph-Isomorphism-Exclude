module

public import GIReduce.LogSquared.Coordinates.LinearSeed

@[expose] public section

/-! # Identify the exact dual representation used by the linear scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [AddCommGroup X] [Module E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)
    (hJ : GI.Simple.inner T ≤ J)
    {F : Type} [Field F] {n : ℕ} (e : PSL(n+2,F) ≃* T)

theorem linear_link (g : SL(n+2,F)) :
    (Q.comap (forgetName e J)).act (innerMap (rename_inner e hJ) g) =
      Q.act (innerAction hJ (e (QuotientGroup.mk' (Subgroup.center SL(n+2,F)) g))) :=
  congrArg Q.act (Subtype.ext (rename_conj e (QuotientGroup.mk' _ g)))

variable [Fintype F] [DecidableEq F]

def linearReader (c : CoverFacts) (hn : 5 ≤ n+2) (w : CoverTable SL(n+2,F)) :
    SL(n+2,F) →* (Dual E X ≃ₗ[E] Dual E X) :=
  let hs : CentralSections.{0} SL(n+2,F) := c.sl (F := F) (n := n) (by omega)
  let _ := perfect_cover F (show 1 ≤ n by omega)
  let q := dualAction (Q.comap (forgetName e J))
  let split : Splits q (innerMap (rename_inner e hJ)) := hs.projective _ _
  reader split w.all

variable (c : CoverFacts) (hn : 5 ≤ n+2) (w : CoverTable SL(n+2,F))
variable [DecidableEq E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

theorem linear_value (D : Inputs Q) (l : Dual (ZMod p) F) :
    let _ := formEq D.spans
    linearSeed hJ D c hn e w l =
      (vector l (labels n) (linearReader Q hJ e c hn w) D.forms).getD 0 := rfl

end Readout

end GI.LogSquared.Coordinates.Native
end
