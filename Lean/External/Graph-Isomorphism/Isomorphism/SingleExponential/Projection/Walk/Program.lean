module

public import Isomorphism.SingleExponential.Projection.Walk.Run
public import Isomorphism.SingleExponential.Projection.Walk.Entry
public import Isomorphism.SingleExponential.Projection.Plan.Program

@[expose] public section

/-!
# Complete machine on the plain input

The reverse walk has two services. Both elementary cases call
the vector service. Perfect factors call the chief service.
There is no separate cost for listing an unbounded quotient.
-/

noncomputable section
namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.SingleExponential.Inflation
open ShortRead.Second
open GI.RAM.QuarticProjection.Inflation.Walk (opening loading priced)

structure PlainProgram (main : GI.CFSG.Factors) (k i e : ℕ)
    (A : ∀ d, Inflated.AffineSolver d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := ordinary main hd h he (A d) e
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (C * (capacity d i N)^b)

variable {main : GI.CFSG.Factors} {k i e : ℕ} {A : ∀ d, Inflated.AffineSolver d i}

theorem assembled (D : StepProgram main (k+2) i e A) :
    Nonempty (PlainProgram main k i e A) := by
  obtain ⟨K⟩ := opening k
  obtain ⟨L⟩ := loading k
  obtain ⟨F⟩ := Walk.closing k
  let P := planProgram (k+1) i
  let E := entryProgram (k+2) i
  obtain ⟨C,b,hp⟩ := priced (Walk.polynomial P K E L D F)
  refine ⟨⟨Walk.code P K E L D F,C,b,?_⟩⟩
  intro d hd N t h he s hs hc
  have hN := t.min_measure.trans h.1
  have hc' := (by decide : 1 ≤ 16).trans (enough (d := d) i hN)
  exact (Walk.run P K E L D F hd t h he s hs hc).mono (hp _ hc')

def program (V : VectorProgram (k+2) i A) (C : ChiefProgram main (k+2) i e) :
    PlainProgram main k i e A :=
  (assembled (compare V C)).some

end GI.RAM.QuarticProjection.SingleExponential.Inflation
