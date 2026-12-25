module

public import GIMachine.First.Affine.Chart.Compile
public import GIMachine.First.Affine.Chart.Seed.Result
public import GIMachine.First.Affine.Chart.Number.Action
public import GIMachine.First.Affine.Chart.Orbit.Result

@[expose] public section

/-!
# Instantiating the seed, orbit and numbered permutation formulas
-/

namespace GI.RAM.First.Affine.Chart

open GI.Tables GI.Tables.Fixed

theorem seed : SeedComputer where
  run := Seed.run
  test := Seed.test
  order := Seed.order

theorem orbit : OrbitComputer where
  reps := Orbit.reps
  index := Orbit.index

theorem numbered : NumberComputer where
  action := Number.action

theorem with_letters {a : ℕ} (r : Rates)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (c : LetterComputer aut) : ActionComputer r aut :=
  compile orbit r aut seed numbered c

end GI.RAM.First.Affine.Chart
