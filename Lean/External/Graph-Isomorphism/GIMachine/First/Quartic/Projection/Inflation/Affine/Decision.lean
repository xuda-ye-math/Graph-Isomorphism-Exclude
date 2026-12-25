module

public import GIMachine.Quartic.Elimination.Data
public import GIReduce.Vector.Affine.Descent.Loop

@[expose] public section

/-!
# Encoding a decision on an affine module

A proper cut carries its echelon rows. The absence of a proper cut
requires a single bit and the underlying proof of simplicity is erased.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open GI.Vector.Affine GI.RAM.Quartic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def decision : Decision M → Bits
  | .inl C => true :: Elimination.rows M.coords.tests C.rows
  | .inr _ => [false]

theorem decision_eq (z : Decision M) :
    decision M z = Codec.nat.list.list.option.put
      (match z with
        | .inl C => some (C.rows.map (Elimination.values M.coords.tests))
        | .inr _ => none) := by
  cases z <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine
