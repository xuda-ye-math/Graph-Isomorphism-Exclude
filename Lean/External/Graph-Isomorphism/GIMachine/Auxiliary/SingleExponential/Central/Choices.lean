module

public import GIMachine.Auxiliary.SingleExponential.Double.Basis
public import GITheory.Auxiliary.SingleExponential.Central.Signed

@[expose] public section

/-!
# Matrix choices in the displayed two-correction problem

Use native coordinates to remove arbitrary field scalars. Only a sign
remains on the section over a subgroup with a large alternating series,
so that section can instead be oriented in prime coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

variable (j : Job)

abbrev nativeZero : Fin j.q.n := ⟨0,j.positive⟩

abbrev primeZero : Fin j.n := ⟨0,Nat.mul_pos j.positive j.positive_degree⟩

abbrev op (u : (RowEnd j.F j.V)ˣ) := j.matrix (asEquiv u)

def choice : Model.Choice j.q.P.D.action :=
  Central.choice j.q.b j.nativeZero j.q.P.D.action j.q.P.D.one

def signed (K : Subgroup j.G) [Finite K] (hs : Forest.Series K) :
    Model.Signed (j.q.P.D.action.comap K.subtype) :=
  Central.Matrices.signed (j.q.P.D.action.comap K.subtype)
    (fun x => j.q.P.D.one x) j.b j.primeZero hs

end GI.RAM.Auxiliary.SingleExponential.Double.Job
