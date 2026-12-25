module

public import GIReduce.Bound.LogSquared.HJ.Signature
import Integration.LogSquared.StringInterface
import Workspace.Degree.StringFinal

/-!
# The upstream string program realizes the short-domain contract

Keep the program existential. No caller needs to unfold recognition or
the implementation of the large-domain recursion.
-/

set_option autoImplicit false

namespace GI.Faithful.Window.HJ

public theorem provider : ∃ (P : Lang.Program) (f : ℕ), Strings P f :=
  ⟨_, _, (strings_iff _ _).mpr Degree.stringSolver_final⟩

end GI.Faithful.Window.HJ
