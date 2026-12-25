module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Select
public import Isomorphism.SingleExponential.Projection.Walk.Interface

@[expose] public section

/-!
# Dispatching the elementary and perfect layers
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer
open GI.SingleExponential.Inflation (capacity width_pos)
open GI.RAM.QuarticProjection.Inflation (bitCase bit_run)
open Formula

structure StepProgram (main : GI.CFSG.Factors) (k i e : ℕ) (A : ∀ d, Inflated.AffineSolver d i) where
  code : Program
  cost : ℕ → ℕ
  poly : Poly cost
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (m : Inflated.Mode 0 B U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (tag m ++ payload N t B U z))
      (s.set 0 (Cyclic.pairs t (GI.SingleExponential.Inflation.step main hd h he (A d) e hb hu.le m z).data))
      (cost (capacity d i N))

theorem power (C b : ℕ) : Poly (fun n => C*n^b) :=
  (Poly.const C).mul (GI.RAM.QuarticProjection.Inflation.Walk.pow_poly b)

def compare {main : GI.CFSG.Factors} {k i e : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    (V : VectorProgram k i A)
    (C : ChiefProgram main k i e) : StepProgram main k i e A where
  code := bitCase (bitCase V.code V.code) (bitCase V.code C.code)
  cost n := 3+(3+(V.C*n^V.b+C.C*n^C.b))
  poly := (Poly.const 3).add ((Poly.const 3).add
    ((power _ _).add (power _ _)))
  run := by
    intro d hd N t h he B U hb hu m z hz s hs clean
    let n := capacity d i N
    let price := V.C*n^V.b+C.C*n^C.b
    cases m with
    | basic m =>
      cases m with
      | listed hw =>
        exact False.elim ((width_pos hu.le).not_ge hw)
      | linear _ v =>
        refine bit_run (n := 3+price) false (bit_run (n := price) true ?_)
        exact (V.run d hd N t h he B U hb hu v z hz s hs clean).mono (by unfold price n; omega)
    | vector v _ _ =>
      refine bit_run (n := 3+price) true (bit_run (n := price) false ?_)
      exact (V.run d hd N t h he B U hb hu v z hz s hs clean).mono (by unfold price n; omega)
    | chief w _ =>
      refine bit_run (n := 3+price) true (bit_run (n := price) true ?_)
      exact (C.run d hd N t h he B U hb hu w z hz s hs clean).mono (by unfold price n; omega)

end GI.RAM.QuarticProjection.SingleExponential.Inflation
