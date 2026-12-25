module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Return
public import GIReduce.Algebra.Finite.Cost.Affine

@[expose] public section

/-!
# Exact branch answers for subspace transport

Only a successful intersection initiates the upper call. Its answer,
shifted by the saved lower representative, is precisely the coset
to be passed to the residual computation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation Formula Image GI.FiniteAlgebra.Transport
open GI.FiniteAlgebra.Dispatch (Result)
open GI.RAM.Quartic.Aligned.Common
open Solvable.Control (runs_of_range leave)

open GI.FiniteAlgebra.Dispatch (Rows effective)
open GI.FiniteAlgebra.Dispatch.Cost (cases_none cases_some along)

variable (X : Job) (C : X.N.Cut) {D : ℕ} (hd : X.N.dimension ≤ D) (a d : ℕ)
    (low : ∀ A : C.lower.Section, ∀ y : Rows A.frame,
      Result y.solutions (Rows.extraCost D) a)
    (upper : ∀ A : C.upper.Section, ∀ y : Rows A.frame,
      Result y.solutions (Rows.extraCost D) d)

abbrev lowerAnswer := low .all (X.request.interior C)

abbrev upperAnswer (b : GeneratorCoset X.N.G) :=
  upper (.inside b.generators) ((X.request.exterior C).restrict b.generators b.rep)

abbrev combined (b : GeneratorCoset X.N.G)
    (hb : b.solutions = (X.request.interior C).solutions) :=
  X.request.second C upper b hb

abbrev splitAnswer :=
  (X.request.split C (effective X.p X.P) hd a d low upper).answer

theorem none_answer (he : (lowerAnswer X C a low).answer = none) :
    splitAnswer X C hd a d low upper = none := by
  unfold splitAnswer Rows.split
  erw [cases_none he,along he]
  rfl

theorem some_answer (b : GeneratorCoset X.N.G)
    (hb : b.solutions = (X.request.interior C).solutions)
    (he : (lowerAnswer X C a low).answer = some b) :
    splitAnswer X C hd a d low upper =
      close X C (combined X C d upper b hb).answer (combined X C d upper b hb).correct := by
  unfold splitAnswer Rows.split
  erw [cases_some he,along he]
  let e := combined X C d upper b hb
  have choice : e.answer = none ∨ ∃ v, e.answer = some v := by
    generalize e.answer = o
    cases o <;> simp
  rcases choice with hz | ⟨v,hz⟩
  · erw [cases_none hz,along hz]
    exact (failure X C _ e.correct hz).symm
  · erw [cases_some hz,along hz]
    have hv : v.solutions = X.request.endpoints C := by
      have ht := e.correct
      rw [hz] at ht
      exact ht
    exact (success X C _ e.correct v hv hz).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split
