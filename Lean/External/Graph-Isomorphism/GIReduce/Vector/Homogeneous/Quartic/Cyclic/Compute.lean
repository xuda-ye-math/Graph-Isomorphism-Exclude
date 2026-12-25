module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Run
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Denominator

@[expose] public section

/-!
# An effective cyclic-or-split selector

The input supplies a permutation cover, its action, and a list of roots.
The algorithm computes the invisible subgroup and grows a class-two
core inside the denoted kernel. On a cyclic outcome it retains a short
preimage list for the terminal service.
-/

namespace GI.Vector.Homogeneous.Relative

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def findCore : A.PreparedTest := A.searchFrom A.denominator A.denominator_eq

def decision : Split.Decision A.linear A.top.ker d u := A.decideSystem (A.plainTest A.findCore)

omit [DecidableEq P] in
theorem terminal_rows {C : Split.Cyclic A.top.ker d u} (l : A.LiftList C) :
    listGroup l.gens = (C.D.map A.top.ker.subtype).comap A.denote ∧
      l.gens.length ≤ Fintype.card P ^ 2 := ⟨l.generated,l.short⟩

end GI.Vector.Homogeneous.Relative
