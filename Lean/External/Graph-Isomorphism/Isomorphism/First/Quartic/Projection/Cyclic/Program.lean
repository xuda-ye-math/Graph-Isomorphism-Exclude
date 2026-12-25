module

public import Isomorphism.First.Quartic.Projection.Cyclic.Realize
public import Isomorphism.First.Quartic.Projection.Cyclic.Entry
public import Isomorphism.First.Quartic.Projection.Listed.Compute

@[expose] public section

/-!
# The cyclic projection program

The same code handles every admissible upper bound, degree and input
coset. The running time is polynomial in the supplied unary cap. In
particular the code does not need an explicit visit count or a choice
of the accounting exponent.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula ShortRead.Second

theorem evaluate : Evaluate := by
  intro α Γ M p V hp
  exact Listed.compute_word M p V hp

theorem executable : Word ports output := output_word evaluate

theorem uniform (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d),
      FitsPowers N t → ∀ s, Clean k s →
      RunsTo p (s.set 0 (capped N t)) (s.set 0 (answer t t.byPowers))
        (A*(projectedCap d N+2+d)^b) :=
  compile k executable

theorem from_packet (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), 0 < A ∧
      ∀ d N (t : TopQuestion d), FitsPowers N t →
      ∀ s : State, s.reg 26 = Codec.nat.put d → Clean k s →
      RunsTo p (s.set 0 (ShortRead.Second.project N t)) (s.set 0 (answer t t.byPowers))
        (Budget A b b N d) :=
  execute k executable

def program (k e : ℕ) : PowersProgram k e :=
  Classical.choice (assemble k e executable)

end GI.RAM.QuarticProjection.Cyclic
