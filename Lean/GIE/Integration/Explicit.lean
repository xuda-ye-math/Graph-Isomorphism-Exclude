module

public import GIE.Backend.FourPoints
public import GITheory.FPT.Classification
import GIE.Integration.Providers

@[expose] public section

/-! # One finite bit program for all explicit requests and the four test tables -/

namespace GIE

open GI GI.LogSquared.Explicit Backend

def Tests (p : RAM.Program) (a b : ℕ) : Prop :=
  let c := FourPoints.cover
  (∃ q : GeneratorCoset c.group, Call p a b 5 (single c c.generators) (some q) ∧
      listGroup q.generators = ⊤) ∧
  (∃ q : GeneratorCoset c.group, Call p a b 5 (single c []) (some q) ∧
      listGroup q.generators = c.denominator) ∧
  Call p a b 5 (blank c 1) none ∧
  (∃ z, Call p a b 5 (blank c 0) z ∧ (GeneratorCoset.interpret z).solutions = Set.univ)

theorem explicit_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), Bound p a b ∧ Tests p a b := by
  obtain ⟨p,a,b,h⟩ := (providers_of_cfsg classification).1
  exact ⟨p,a,b,h,four_calls h (by decide) FourPoints.bound⟩

end GIE
