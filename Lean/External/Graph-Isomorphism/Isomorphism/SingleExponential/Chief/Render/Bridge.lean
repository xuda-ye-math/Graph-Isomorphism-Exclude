module

public import Isomorphism.SingleExponential.Chief.Render.Fixed
public import Isomorphism.SingleExponential.Chief.Render.Installed
public import Isomorphism.SingleExponential.Chief.Render.Matches

@[expose] public section

/-!
# Combining local comparison with the observed chart

The quotient measurements give a reading for scalar restoration. The
coset traversal starts from the given ambient generators and the chosen
label. All subgroup comparisons take place in its stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

-- No row traversal here inspects the recognition search.
attribute [local irreducible] Frame.Chief.letterCount

theorem fixed_visible_of_branch {aux : GI.RAM.Auxiliary.SingleExponential.Solver}
    (branch : BranchVisible aux) : FixedVisible aux := by
  intro α Γ d z w l r hr
  let : ∀ i, Nontrivial (z i).M.V := fun i => (z i).C.nontrivial
  obtain ⟨_,hc⟩ := w.layers.jointColumnsAt w.degree w.scale
    (fun i => (z i).main) r hr
  obtain ⟨_,v⟩ := w.restoreVisible aux r hc
  have hs := w.tails r hr l (w.subgroupMatches r hr)
  exact w.fixedWord r hr branch hs v

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
