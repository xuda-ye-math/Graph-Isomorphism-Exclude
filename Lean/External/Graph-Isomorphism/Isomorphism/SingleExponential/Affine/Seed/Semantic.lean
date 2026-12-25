module

public import Isomorphism.SingleExponential.Affine.Seed.Cell
public import Isomorphism.Quartic.Affine.Nonprincipal.Semantic
public import Isomorphism.Quartic.Affine.Induced.Interface

@[expose] public section

/-!
# The induced diagonal query for the new affine service

The left and right generator columns are unchanged. The independent
product retains the literal output of each local homogeneous test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.FiniteAlgebra.Transport

variable {a i : ℕ}

namespace Semantic

def singleExponential (aux : Seed.Solver) (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    Semantic i where
  answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.singleExponentialService (w.label 1) aux (H d) hs ho
    (M.solve L.chart.action E L.allowed).1
  exact_answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.singleExponentialService (w.label 1) aux (H d) hs ho
    (M.solve_exact L.chart.action E L.allowed).trans (L.exact hs)

end Semantic

namespace PerfectCase

variable (aux : Seed.Solver) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) (z : PerfectCase i)

def singleExponentialService := Seed.localService z.w (H z.d) z.hs z.noOrigin aux

def singleExponentialQuery : Induced.Pull (Short.power a i + 1) where
  d := z.d
  N := z.N
  hd := z.hd
  hN := z.h.large
  p := z.p
  P := z.P
  M := z.M
  m := z.m
  u := z.u
  view := z.view
  n := (z.singleExponentialService aux H).chart.width
  f := (z.singleExponentialService aux H).chart.action
  allowed := (z.singleExponentialService aux H).allowed
  hn := (z.singleExponentialService aux H).small_domain z.hs z.noOrigin z.h.card

theorem singleExponentialQuery_output (E : Short.Engine) :
    (z.singleExponentialQuery aux H).output E = Solvable.reply z.u ((Semantic.singleExponential aux i E H).backend.answer z) := rfl

end PerfectCase
end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
