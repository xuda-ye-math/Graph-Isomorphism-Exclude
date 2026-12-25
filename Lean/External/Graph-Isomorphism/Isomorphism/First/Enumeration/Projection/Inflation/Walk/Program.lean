module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Program
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Plan.Program
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Chief
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Entry
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Run
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Select

@[expose] public section

/-!
# Ordinary residual program from the four layer algorithms
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer GI.Enumeration.Inflation
open ShortRead.Second

variable {main : GI.CFSG.Factors} {k i e r : ℕ} {A : ∀ d, Inflated.AffineSolver d i} {ha : ∀ d, (A d).Priced r}

theorem enumerationAssembled (D : EnumerationStepProgram main (k+2) i e A ha) :
    Nonempty (OrdinaryResidual k (fun d hd => projection main hd (A d) (ha d) e)) := by
  obtain ⟨K⟩ := Walk.opening k
  obtain ⟨L⟩ := Walk.loading k
  obtain ⟨F⟩ := Walk.closing k
  let P := enumerationPlanProgram (k+1) i
  let E := enumerationEntryProgram (k+2) i
  obtain ⟨C,b,hp⟩ := Walk.priced (Walk.enumerationPolynomial P K E L D F)
  refine ⟨⟨Walk.enumerationCode P K E L D F,C,b,?_⟩⟩
  intro d hd N t h he s hs hc
  have hN := t.min_measure.trans h.1.1.1.1
  have hc' := (by decide : 1 ≤ 16).trans (enough (d := d) i hN)
  refine (Walk.enumerationRun P K E L D F hd t h he s hs hc).mono ((hp _ hc').trans ?_)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact (Walk.capacity_fee_enumeration t i N e (outcome main hd h.1.1.1 he (A d) (ha d) e).data.visits hN).trans
    (Nat.le_add_left _ _)

def enumerationProgram (L : EnumerationListedProgram (k+2) i) (P : EnumerationBasicLinearProgram (k+2) i)
    (V : EnumerationVectorProgram (k+2) i A ha) (C : EnumerationChiefProgram main (k+2) i e) :
    OrdinaryResidual k (fun d hd => projection main hd (A d) (ha d) e) :=
  (enumerationAssembled (enumerationCompare L P V C)).some

end GI.RAM.QuarticProjection.Inflation
