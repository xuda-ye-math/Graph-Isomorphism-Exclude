module

public import Isomorphism.First.Quartic.Projection.Wide.Program
public import Isomorphism.First.Quartic.Projection.Wide.Link
public import Isomorphism.First.Quartic.Projection.Wide.Sweep

@[expose] public section

/-!
# Realizing the wide quotient from an ordinary projection

The ordinary program works one scratch register higher while the
original question is suspended. Its answer is first lifted to the two
input cosets, then filtered by the affine comparison at every level.
The correctness hypothesis for the ordinary solver supplies the
membership proof required by that comparison.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful

variable {k i e : ℕ} {A : ∀ d, 5 ≤ d → OrdinaryProjection d i}

def program (ha : ∀ d hd, (A d hd).Correct) (O : OrdinaryProgram (k+1) e A) :
    WideProgram k (fun d hd => (A d hd).extend (ha d hd) e) :=
  Classical.choice (link ha O sweep)

end GI.RAM.QuarticProjection.Wide
