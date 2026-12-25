module

public import CFSG.Open.MonsterY443Defs
import CFSG.Open.MonsterY443Finiteness

/-!
# The simplicity and order of CFSG's model of the Monster

AxiomMath/CFSG builds the Monster as the derived subgroup of the presented group `Y₄₄₃`
(`CFSG.Open.MonsterY443Derived`) and proves that this subgroup is simple
(`CFSG.Open.Thm.monster_y443_derived_simple`) and gives its order
(`CFSG.Open.Thm.monster_y443_derived_card`). This file restates those facts as
`Maroti.isSimpleGroup_monsterY443Derived` and `Maroti.card_monsterY443Derived`.

The proof is imported privately. A file that imports this one therefore loads only the
definition of the group, not the many modules behind its proof. This keeps
`Maroti.Sporadic.AutBound` and `Maroti.Sporadic.J1BM` within the number of files one Lean process
can map into memory.
-/

public section

namespace Maroti

/-- The derived subgroup of `Y₄₄₃`, AxiomMath/CFSG's model of the Monster, is simple. -/
theorem isSimpleGroup_monsterY443Derived : IsSimpleGroup CFSG.Open.MonsterY443Derived :=
  CFSG.Open.Thm.monster_y443_derived_simple

/-- The order of the derived subgroup of `Y₄₄₃`, AxiomMath/CFSG's model of the Monster. -/
theorem card_monsterY443Derived :
    Nat.card CFSG.Open.MonsterY443Derived =
      808017424794512875886459904961710757005754368000000000 :=
  CFSG.Open.Thm.monster_y443_derived_card

end Maroti
