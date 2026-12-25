module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Chief
public import GIReduce.Bound.Quartic.Inflation.Step
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Dispatching the four layer computations

Each selector consumes its bit once. The two local linear cases
have distinct programs. All leaves use the same saved-register
contract and no branch has to reconstruct the mode proof.
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer
open GI.Quartic.Inflation (capacity)
open Formula

def bitCase (l r : Program) : Program :=
  .branch (.top 0) (.seq (.op (.pop 0)) r) (.seq (.op (.pop 0)) l)

theorem bit_run {l r : Program} {s t : State} {w : Bits} {n : ℕ} (b : Bool)
    (h : RunsTo (if b then r else l) (s.set 0 w) t n) :
    RunsTo (bitCase l r) (s.set 0 (b::w)) t (3+n) := by
  rw [show 3+n = 1+(1+1+n) by omega]
  cases b with
  | false => exact RunsTo.choose_no (by simp [Test.eval]) ((pop s false w).seq h)
  | true => exact RunsTo.choose_yes (by simp [Test.eval]) ((pop s true w).seq h)

structure StepProgram (k i e : ℕ) {r : ℕ} (A : ∀ d, Inflated.AffineSolver d i)
    (ha : ∀ d, (A d).Priced r) where
  code : Program
  cost : ℕ → ℕ
  poly : Poly cost
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (m : Inflated.Mode (allowance d N) B U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (tag m ++ payload N t B U z))
      (s.set 0 (Cyclic.pairs t (GI.Quartic.Inflation.step h.1.1.1 he (A d) (ha d) e hb hu.le m z).data))
      (cost (capacity d i N))

theorem power (C b : ℕ) : Poly (fun n => C*n^b) :=
  (Poly.const C).mul (Walk.pow_poly b)

def compare {k i e r : ℕ} {A : ∀ d, Inflated.AffineSolver d i} {ha : ∀ d, (A d).Priced r}
    (L : ListedProgram k i) (P : BasicLinearProgram k i) (V : VectorProgram k i A ha)
    (C : ChiefProgram k i e) : StepProgram k i e A ha where
  code := bitCase (bitCase L.code P.code) (bitCase V.code C.code)
  cost n := 3+(3+(L.C*n^L.b+P.C*n^P.b+V.C*n^V.b+C.C*n^C.b))
  poly := (Poly.const 3).add ((Poly.const 3).add
    ((((power _ _).add (power _ _)).add (power _ _)).add (power _ _)))
  run := by
    intro d hd N t h he B U hb hu m z hz s hs clean
    let n := capacity d i N
    let price := L.C*n^L.b+P.C*n^P.b+V.C*n^V.b+C.C*n^C.b
    cases m with
    | basic m =>
      cases m with
      | listed hw =>
        refine bit_run (n := 3+price) false (bit_run (n := price) false ?_)
        exact (L.run d hd N t h he B U hb hu hw z hz s hs clean).mono (by unfold price n; omega)
      | linear hsol v =>
        refine bit_run (n := 3+price) false (bit_run (n := price) true ?_)
        exact (P.run d hd N t h he B U hb hu hsol v z hz s hs clean).mono (by unfold price n; omega)
    | vector v hn hl =>
      refine bit_run (n := 3+price) true (bit_run (n := price) false ?_)
      exact (V.run d hd N t h he B U hb hu v hn hl z hz s hs clean).mono (by unfold price n; omega)
    | chief w hl =>
      refine bit_run (n := 3+price) true (bit_run (n := price) true ?_)
      exact (C.run d hd N t h he B U hb hu w hl z hz s hs clean).mono (by unfold price n; omega)

end GI.RAM.QuarticProjection.Inflation
