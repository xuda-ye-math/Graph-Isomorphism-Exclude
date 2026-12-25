module

public import Isomorphism.First.Quartic.Projection.Exhaustive

@[expose] public section

/-!
# From a layer procedure to a top program

Only the code for the last branch varies. The reader, the quick
containment tests and the exhaustive procedure are common to every
choice of structural solver and parameter.
-/

noncomputable section

namespace GI.RAM.QuarticProjection

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large ShortRead.Second

def program (k : ℕ) (layers : Program) : Program :=
  .seq (selector k) (dispatch (exhaustiveCode k) layers)

variable {k : ℕ} {c : Rules} {P : Projections c} (L : Layers k P)

def top : TopProgram k P := Classical.choose (assemble_code (exhaustive k) L)

theorem top_code : (top L).code = program k L.code :=
  Classical.choose_spec (assemble_code (exhaustive k) L)

theorem run (d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex c.index N t)
    (s : State) (hd' : s.reg 26 = Codec.nat.put d) (hs : Clean k s) :
    let z := (P d hd).solve N t h
    RunsTo (program k L.code) (s.set 0 (project N t)) (s.set 0 (answer t z.1))
      ((top L).A * (N+2+d+z.2)^(top L).b) := by
  rw [← top_code]
  exact (top L).run d hd N t h s hd' hs

end GI.RAM.QuarticProjection
