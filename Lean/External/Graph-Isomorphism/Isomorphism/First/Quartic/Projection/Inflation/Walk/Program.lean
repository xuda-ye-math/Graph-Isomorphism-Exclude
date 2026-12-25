module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Run
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Entry
public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Program

@[expose] public section

/-!
# Ordinary residual program from the four layer algorithms

The queue, plan builder, trivial-quotient comparison, and projection
are fixed by this construction. Only the local calls depend on the
implementation of the four layer calculations.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer GI.Quartic.Inflation
open ShortRead.Second

variable {k i e r : ℕ} {A : ∀ d, Inflated.AffineSolver d i} {ha : ∀ d, (A d).Priced r}

theorem assembled (D : StepProgram (k+2) i e A ha) :
    Nonempty (OrdinaryResidual k (fun d _ => projection (A d) (ha d) e)) := by
  obtain ⟨K⟩ := Walk.opening k
  obtain ⟨L⟩ := Walk.loading k
  obtain ⟨F⟩ := Walk.closing k
  let P := planProgram (k+1) i
  let E := entryProgram (k+2) i
  obtain ⟨C,b,hp⟩ := Walk.priced (Walk.polynomial P K E L D F)
  refine ⟨⟨Walk.code P K E L D F,C,b,?_⟩⟩
  intro d hd N t h he s hs hc
  have hN := t.min_measure.trans h.1.1.1.1
  have hc' := (by decide : 1 ≤ 16).trans (enough (d := d) i hN)
  refine (Walk.run P K E L D F hd t h he s hs hc).mono ((hp _ hc').trans ?_)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact (Walk.capacity_fee t i N e (outcome h.1.1.1 he (A d) (ha d) e).data.visits hN).trans
    (Nat.le_add_left _ _)

def program (L : ListedProgram (k+2) i) (P : BasicLinearProgram (k+2) i)
    (V : VectorProgram (k+2) i A ha) (C : ChiefProgram (k+2) i e) :
    OrdinaryResidual k (fun d _ => projection (A d) (ha d) e) :=
  (assembled (compare L P V C)).some

end GI.RAM.QuarticProjection.Inflation
