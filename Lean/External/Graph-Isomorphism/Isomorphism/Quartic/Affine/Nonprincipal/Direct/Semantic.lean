module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Agreement
public import Isomorphism.Quartic.Affine.Nonprincipal.Semantic
public import Isomorphism.Quartic.Affine.Induced.Interface

@[expose] public section

/-!
# The direct orbit backend on the original narrow diagonal

The local chart and its width are unchanged. The local solver now runs
a capped orbit and returns its own ordered representatives, independently
of the numbering of the cover. The later diagonal call receives exactly
those representatives in exactly that order.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.FiniteAlgebra.Transport

variable {a i : ℕ}

namespace Semantic

def direct (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    Semantic i where
  answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.directService (w.label 1) (H d) hs ho
    (M.solve L.chart.action E L.allowed).1
  exact_answer {_ _ d _} _ _ _ {M} _ _ _ hs ho w :=
    let L := w.directService (w.label 1) (H d) hs ho
    (M.solve_exact L.chart.action E L.allowed).trans (L.exact hs)

end Semantic

namespace PerfectCase

variable (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) (z : PerfectCase i)

def localService := z.w.directService (z.w.label 1) (H z.d) z.hs z.noOrigin

def query : Induced.Pull (Short.power a i + 1) where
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
  n := (z.localService H).chart.width
  f := (z.localService H).chart.action
  allowed := (z.localService H).allowed
  hn := (z.localService H).small_domain z.hs z.noOrigin z.h.card

theorem query_output (E : Short.Engine) :
    (z.query H).output E = Solvable.reply z.u ((Semantic.direct i E H).backend.answer z) := rfl

theorem no_positions : (z.localService H).requestsTotal = 0 :=
  z.w.directService_total (z.w.label 1) (H z.d) z.hs z.noOrigin

theorem ordered_regular (E : Short.Engine)
    (ht : z.w.order (z.w.label 1) ≤ Job.Seed.cap z.d a) :
    (z.query H).output E = z.output E H := by
  let pull (L : Job.Seed.Service a z.w (z.w.label 1)) :=
    Solvable.reply z.u (z.M.solve L.chart.action E L.allowed).1
  change pull (z.localService H) = pull (z.w.service (z.w.label 1) (H z.d) z.hs z.noOrigin)
  rw [localService,z.w.directService_regular _ _ _ _ ht]

end PerfectCase
end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
