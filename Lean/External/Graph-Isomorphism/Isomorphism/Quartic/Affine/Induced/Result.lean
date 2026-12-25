module

public import Isomorphism.Quartic.Affine.Induced.Prepare
public import Isomorphism.Quartic.Affine.Induced.Pull
public import Isomorphism.Quartic.Affine.Induced.Conditional
public import Isomorphism.Quartic.Affine.Seed.Flow

@[expose] public section

/-!
# Execution of the principal terminal step

The terminal word is a saved copy of the entire principal instance followed by
one short-domain query. Pullback keeps the copy untouched. The pending word
therefore has exactly the form consumed by the digit restart, including the
numbering and the order of the original generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (A : Frame.Images) (solve : Merged.Visible A)

include solve in
theorem save_query :
    Descent.Routine (fun z : Principal.Final a i => z.d) (fun z => z.cap)
      Principal.Final.input (fun z => Driver.frame z.input ++ (request A z).input) := by
  intro α z k
  apply Seed.scaled (d := fun t => (z t).d) (N := fun t => (z t).N) i _ _
    (fun t => (z t).hd) (fun t => (z t).h.large)
  intro Γ hx _ hw
  have f := FinalData.read (z := z) hx
  exact (Fields.frame_word hx).append (f.known A solve hw).write

include solve in
theorem ending_runs (E : Short.Engine)
    (short : Descent.Intersections i (Price.domainPower a i) E) (digits : Digit.Runs i E) :
    (ending A E a i).Runs := by
  intro α z k
  have call := (pulls short (fun t => request A (z t)) (k+1)).framed (fun t => (z t).input)
  have post := complete A E digits z k
  exact (save_query A solve z k).seq (call.seq post)

end GI.RAM.First.Quartic.Inflation.Affine.Induced

