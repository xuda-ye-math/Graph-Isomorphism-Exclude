module

public import Isomorphism.Enumeration.Lower.Build
public import Isomorphism.Enumeration.Lower.Assembly
public import Isomorphism.Enumeration.Upper.Program
public import Isomorphism.Enumeration.Upper.Interpreter

@[expose] public section

/-!
# The full prepared-table program

A fixed register reserve suffices for the lower chief-series loop
and the upper orbit loop. The two loops share the same prepared
radical header and make requests through the ordinary pair port.
-/

noncomputable section

namespace GI.Enumeration.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers GI.Tables
open GI.RAM GI.RAM.First.Affine

variable (deg k : ℕ) (r : Rates) (hk : deg + max 25 (Transitive.width r) ≤ k)

def prepared : PreparedBlock deg k r :=
  (Lower.Stage.build deg k (Layers.Enumeration.headerSpec r) (by omega)).prepared
    (Upper.build (Transitive.block r (deg := deg) (k := k) (by omega)) (by omega))

theorem prepared_code :
    (prepared deg k r hk).code =
      (Lower.Stage.build deg k (Layers.Enumeration.headerSpec r) (by omega)).program
        (Upper.build (Transitive.block r (deg := deg) (k := k) (by omega)) (by omega)) :=
  Lower.Stage.prepared_code _ _

theorem prepared_program :
    (prepared deg k r hk).code =
      .seq (.basic ((Lower.Case.entry r).code (deg + 13)))
        (Control.program deg
          ⟨Lower.Round.low (Layers.Enumeration.headerSpec r) deg,
            Upper.code (Transitive.block r (deg := deg) (k := k) (by omega)),
            Lower.Round.next (Layers.Enumeration.headerSpec r)
              (Lower.ImposeBlock.build deg k r (by omega))⟩) := by
  obtain ⟨lo, step⟩ := Lower.Stage.build_code (deg := deg) (k := k)
    (Layers.Enumeration.headerSpec r) (by omega)
  rw [prepared_code, Lower.Stage.program, Lower.Stage.code, lo, step]
  rfl

end GI.Enumeration.Table

end
