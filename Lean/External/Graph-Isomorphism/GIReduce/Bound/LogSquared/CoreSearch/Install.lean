module

public import GIReduce.Bound.LogSquared.CoreSearch.Implementation
public import GIReduce.Bound.LogSquared.VectorEntry.Dispatch

@[expose] public section

/-!
# Install the relative search and expose its exact trace
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
noncomputable section
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Split GI.Tables GI.Tables.Fixed GI.Bound
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
variable {d m n W fee : ℕ}

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track Track.Cost
variable {e b : ℕ} {j : Internal d} {R : Frame j}
set_option exponentiation.threshold 32768

variable {z : ℕ}

/-- The witness for the abstract search includes the ordered-list replacement.
The marker fee is charged at every permitted atom visit. It still needs a
bit implementation when the dialogue is compiled. -/
structure Installed (R : Frame j) (e fee budget : ℕ) where
  atoms : Implementation d
  run : VectorEntry.Search R e budget
  exact {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (VectorEntry.size j e)) (hr : A.roots.length ≤ (VectorEntry.size j e)^12)
    (path : Reaches R e A.profile) :
    let D := run N A hn hr path
    D.test = A.findCore ∧ D.cost = (choose A fee).2

def install (main : GI.CFSG) (hf : fee ≤ workFee j b) (hrate : rate e b ≤ z) :
    Installed R e fee (workFee j z) where
  atoms := implementation main d
  run _ A hn hr _ := ⟨(choose A fee).1,(choose A fee).2,
    (price A hn hr hf).trans (Cost.embed hrate hrate)⟩
  exact _ A _ _ _ := ⟨choice_eq A fee,rfl⟩

end
end GI.LogSquared.Wide.CoreSearch
