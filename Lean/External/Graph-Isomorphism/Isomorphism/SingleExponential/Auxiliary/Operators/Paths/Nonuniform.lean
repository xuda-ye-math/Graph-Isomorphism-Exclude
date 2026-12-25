module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformRender

@[expose] public section

/-!
# Nonuniform paths

At the first stage with distinct arrival maps, orient an offending pair
from the smaller vertex orbit. A full pair table gives a proper local
coefficient demand. A proper table gives either a strict comparison over
the group or a board of comparisons over the row stabilizers.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.RAM.Auxiliary.SingleExponential.Components

noncomputable section

def Nonuniform.task {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (m : ℕ) (hf : q.full) (he : q.individual)
    (hp : q.goal ≠ Set.univ) (cap : q.Capacity (m - 1)) (room : q.ambient.1 ≤ m ^ 4)
    (hu : ¬ StageUniform q hf he hp) : Nonuniform.Task where
  p := p
  G := G
  X := X
  W := W
  q := q
  hf := hf
  he := he
  bad := hp
  mismatch := hu
  m := m
  cap := cap
  room := room

def nonuniformCase : NonuniformCase where
  run q m hf he hp cap room hu := (Nonuniform.task q m hf he hp cap room hu).run
  physical := by
    intro α Γ p m _ G X W _ _ _ _ _ _ _ q hf he hp cap room hu h _
    exact Nonuniform.physical (a := fun i =>
      Nonuniform.task (q i) (m i) (hf i) (he i) (hp i) (cap i) (room i) (hu i)) h

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
