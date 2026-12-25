module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Installed

@[expose] public section

/-!
# Reduction to the visible ordinary controller

The solvable procedure and both affine leaves are fixed in the code.
Only the correctness and time of the physical ordinary components are
still required in this reduction. They are quantified at the installed
rates and at the graph program's actual register budget.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM.First.Quartic.Inflation.Solvable (solver)
variable (main : GI.CFSG.Factors)
    (B : OrdinaryRAM.Components) (ok : Ready main solver B)

def realized : RAM.Program :=
  GI.Enumeration.Table.fixedProgram (intersections main solver B ok).program

theorem realized_witness :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers (realized main B ok) G H input (EnumerationBudget C a b n d) :=
  GI.Enumeration.Table.fixed_witness main (intersections main solver B ok)

include ok in
theorem enumeration_of_components : UniformEnumerationGI :=
  GI.Enumeration.Table.uniform_of_fixed main (intersections main solver B ok)

end GI.Quartic.Model.Reduced.Installed
