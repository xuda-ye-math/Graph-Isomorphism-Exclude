module

public import GIMachine.Quartic.Affine.Nonprincipal.Packet
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Branches

@[expose] public section

/-!
# Input and output of the perfect chief-section branch

This interface retains the original affine packet after the ordered
section generators and the seed. The local matrix routine returns its
transporter on the original group. The caller shortens this transporter.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Faithful GI.Vector.Affine

structure PerfectCase (i : ℕ) extends Descent.NonprincipalCase i where
  w : x.Seed

variable {a i : ℕ} (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

namespace PerfectCase

variable (z : PerfectCase i)

def input := seedBytes z.u z.w ++ z.toNonprincipalCase.input

def answer :=
  let L := z.w.service (z.w.label 1) (H z.d) z.hs z.noOrigin
  (z.M.solve L.chart.action E L.allowed).1

def output := Solvable.reply z.u (answer E H z)

theorem exact_answer : GI.FiniteAlgebra.Transport.answers (answer E H z) = z.x.solutions :=
  let L := z.w.service (z.w.label 1) (H z.d) z.hs z.noOrigin
  (z.M.solve_exact L.chart.action E L.allowed).trans (L.exact z.hs)

end PerfectCase

def PerfectRoutine (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :=
  Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.cap)
    PerfectCase.input (PerfectCase.output E H)

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
