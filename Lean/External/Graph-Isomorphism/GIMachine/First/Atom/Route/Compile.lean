module

public import GIMachine.First.Atom.Route.Local
public import GIMachine.First.Atom.Recursion.Concrete
public import GIMachine.First.Atom.Extract.Result
public import GIMachine.First.Atom.Exposure.Result

@[expose] public section

/-!
# Compiling the piece, faithful atom and bottom-section searches

The local primitive relay is reused at every depth. All ordered
generator transfers, the choice of a faithful domain, and the
extraction of an atom from successive pieces are included here.
-/

namespace GI.RAM.First.Atom.Route

variable (solve : PrimitiveStep)

include solve

theorem pieces : PieceComputer :=
  machine Job.route (fun x hn hg => Job.transition x hn hg solve)

theorem faithful : FaithfulComputer :=
  by
    intro α Γ v inst s hs hn hg
    exact extract (pieces solve) v s hs hn hg

theorem compile : Finder := Exposure.finder (faithful solve)

end GI.RAM.First.Atom.Route
