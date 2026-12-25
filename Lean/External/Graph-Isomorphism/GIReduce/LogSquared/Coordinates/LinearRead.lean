module

public import GIReduce.LogSquared.Coordinates.SourceLists

@[expose] public section

/-! # Retain the covector list returned by the linear scan -/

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

include hi hp hd in
def linear (c : CoverFacts) (hn : 5 ≤ n+2)
    (e : PSL(n+2,F) ≃* T) (w : CoverTable SL(n+2,F))
    (l : Dual (ZMod p) F) (hl : l 1 = 1) : Output Q := by
  have hs : CentralSections.{0} SL(n+2,F) := c.sl (F := F) (n := n) (by omega)
  exact found Q ((covectors (by omega) (hs.projective _ _) w.all l (labels n)
    D.spans D.forms (renameGenerators e D.generators) (finrank E X)).map
      (fun z => dualProducts z.2))
    (sl_readout (by omega) hp e hJ hi hd (hs.projective _ _) w hl (labels n)
      D.spans D.separates D.generates)

end Readout

end GI.LogSquared.Coordinates.Native
end
