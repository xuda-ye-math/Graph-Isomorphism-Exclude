module

public import Isomorphism.Quartic.Affine.Nonprincipal.Backend

@[expose] public section

/-!
# A perfect-section implementation independent of the numbering

An implementation chooses one ordered transporter before the faithful
permutation numbering is supplied. Specialization to a packet recovers
exactly the answer used by the corresponding RAM subroutine.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.FiniteAlgebra.Transport Descent

structure Semantic (i : ℕ) where
  answer : ∀ {p N d : ℕ} {P : Type} [Fact p.Prime] [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M),
    M.Envelope i N → 0 < M.dimension → M.action.Simple → ¬ Principal M.action x.f →
      x.Seed → Option (GeneratorCoset M.G)
  exact_answer : ∀ {p N d : ℕ} {P : Type} [Fact p.Prime] [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M)
    (h : M.Envelope i N) (hn : 0 < M.dimension) (hs : M.action.Simple)
    (ho : ¬ Principal M.action x.f) (w : x.Seed),
    answers (answer x h hn hs ho w) = x.solutions

namespace Semantic

variable {i : ℕ} (s : Semantic i)

def backend : Backend i where
  answer z := s.answer z.x z.h z.hn z.hs z.noOrigin z.w
  exact_answer z := s.exact_answer z.x z.h z.hn z.hs z.noOrigin z.w

def run {p N d : ℕ} {P : Type} [Fact p.Prime] [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M)
    (h : M.Envelope i N) (hn : 0 < M.dimension) (hs : M.action.Simple)
    (ho : ¬ Principal M.action x.f) : x.Reply :=
  match (x.first hs ho).out with
  | .inl r => r
  | .inr w => x.finish (s.answer x h hn hs ho w) (s.exact_answer x h hn hs ho w)

theorem run_eq (z : NonprincipalCase i) :
    s.backend.run z = s.run z.x z.h z.hn z.hs z.noOrigin := by
  unfold Backend.run run
  cases (z.x.first z.hs z.noOrigin).out <;> rfl

variable {a : ℕ}

def original (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    Semantic i where
  answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.service (w.label 1) (H d) hs ho
    (M.solve L.chart.action E L.allowed).1
  exact_answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.service (w.label 1) (H d) hs ho
    (M.solve_exact L.chart.action E L.allowed).trans (L.exact hs)

theorem original_backend (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    (original i E H).backend = Backend.original i E H := rfl

end Semantic
end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
