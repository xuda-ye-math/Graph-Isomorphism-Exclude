module

public import Isomorphism.Quartic.Affine.Principal.Attach
public import GIMachine.Quartic.Affine.Advance.Cost

@[expose] public section

/-!
# Controlled RAM realization of the principal reduction

The remaining inputs are the layer advances, the two packing
operations and the ordered terminal procedure. Both loops are
implemented with their own explicit polynomial bounds.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

theorem Chain.traverses (adv : Advances i H) (join : Assembles) : Chain.Traverses H i := by
  obtain ⟨c,hc⟩ := advance_bound i a
  obtain ⟨b,hb⟩ := packed_bound i a
  exact Collect.traverse H adv join (Collect.power c b)
    (fun z => Collect.tape_bound z H (hc z) (hb z))

theorem Chain.builds (adv : Advances i H) (join : Assembles) : Chain.Builds H i :=
  Chain.build H (Chain.traverses H adv join)

theorem Ending.runs (T : Ending a i) (adv : Advances i H) (join : Assembles)
    (r : T.Runs) : LinearRoutine (T.solver H) :=
  T.attach H (Chain.builds H adv join) r

theorem runs_standard (E : Short.Engine) (adv : Advances i H) (join : Assembles)
    (r : Finishes a i E) : PrincipalRoutine i E H :=
  attach_standard H E (Chain.builds H adv join) r

end GI.RAM.First.Quartic.Inflation.Affine.Principal
