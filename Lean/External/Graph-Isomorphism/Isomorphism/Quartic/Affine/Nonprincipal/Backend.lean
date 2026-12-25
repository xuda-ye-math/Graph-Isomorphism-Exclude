module

public import Isomorphism.Quartic.Affine.Nonprincipal.Perfect

@[expose] public section

/-!
# A replaceable perfect-section subroutine

The first visible section fixes the ordered input of the subroutine.
An alternative correct transporter may use another generator order.
The caller shortens that actual transporter, so all later stages can
refer to the same ordered answer without an extensional replacement.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.FiniteAlgebra.Transport Descent

structure Backend (i : ℕ) where
  answer : ∀ z : PerfectCase i, Option (GeneratorCoset z.M.G)
  exact_answer : ∀ z, answers (answer z) = z.x.solutions

namespace Backend

variable {i : ℕ} (b : Backend i)

def routine := Routine (fun z : PerfectCase i => z.d) (fun z => z.cap)
  PerfectCase.input (fun z => Solvable.reply z.u (b.answer z))

def finish (z : PerfectCase i) : z.x.Reply :=
  z.x.finish (b.answer z) (b.exact_answer z)

def run (z : NonprincipalCase i) : z.x.Reply :=
  match (z.x.first z.hs z.noOrigin).out with
  | .inl r => r
  | .inr w => b.finish ⟨z,w⟩

def result (z : NonprincipalCase i) := Solvable.reply z.u (b.run z).answer

variable {a : ℕ} (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def original (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : Backend i :=
  ⟨PerfectCase.answer E H,PerfectCase.exact_answer E H⟩

theorem original_run (z : NonprincipalCase i) :
    (original i E H).run z = (z.x.nonprincipal E (H z.d) z.hs z.noOrigin).1 := by
  unfold run Job.nonprincipal Job.compute
  cases (z.x.first z.hs z.noOrigin).out <;> rfl

end Backend
end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
