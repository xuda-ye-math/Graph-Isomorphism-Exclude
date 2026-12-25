module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Policy
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# A uniform affine procedure with a replaceable perfect-section solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Tables

variable {i b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

def EnumerationLinearRoutine := Routine (fun z : LinearCase i => z.d) (fun z => z.enumerationCap)
  LinearCase.packet (fun z => Solvable.reply z.u
    ((L z.d).run z.M z.h z.hn z.hs z.v z.w).answer)

def EnumerationNonlinearRoutine := Routine (fun z : NonprincipalCase i => z.d) (fun z => z.enumerationCap)
  (fun z => z.input) (fun z => Solvable.reply z.u
    (s.run z.x z.h z.hn z.hs z.noOrigin).answer)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
