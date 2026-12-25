module

public import GIMachine.Quartic.Affine.Advance.Code

@[expose] public section

/-!
# The final restriction and its packed permutation quotients
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {a R : ℕ}

def chainCode (u : M.G →* Perm m) (C : M.Chain a R) :=
  Driver.frame (record u C.last) ++ packedCode (u.comp C.last.embed) C.packed

end GI.RAM.First.Quartic.Inflation.Affine.Principal
