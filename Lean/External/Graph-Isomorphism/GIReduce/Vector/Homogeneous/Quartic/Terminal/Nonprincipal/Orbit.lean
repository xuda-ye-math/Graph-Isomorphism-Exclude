module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Enumeration
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Screen

@[expose] public section

/-!
# Exact output size before compression

A successful direct orbit returns the two Schreier generators at
each row word for every local generator. The table construction
itself is shared with the ordinary local solver.
-/

namespace GI.Vector.Affine.Job.Seed.OrbitRow

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} {w : x.Seed}
    {i : w.Index} (s : w.OrbitRow i) (j : w.Index)

theorem raw_length {b : GeneratorCoset (w.labels.stabilizer i)} (hb : s.raw j = some b) :
    b.generators.length = s.words.length * (2 * (w.localGens i).length) := by
  let := w.componentEq i
  exact Orbit.read_length _ _ _ _ _ hb

end GI.Vector.Affine.Job.Seed.OrbitRow
