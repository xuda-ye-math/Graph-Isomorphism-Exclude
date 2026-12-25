module

public import GIReduce.Bound.LogSquared.HJ.Signature
public import Workspace.Degree.Interface

/-!
# Identifying the machine contract with the upstream theorem

The root value, including all ten fields, the solution set, its
canonical encoding and the real cost all agree by reduction.
-/

set_option autoImplicit false

namespace GI.Faithful.Window.HJ

public theorem strings_iff (P : Lang.Program) (f : ℕ) :
    Strings P f ↔ Degree.StringSolver P f := Iff.rfl

end GI.Faithful.Window.HJ
