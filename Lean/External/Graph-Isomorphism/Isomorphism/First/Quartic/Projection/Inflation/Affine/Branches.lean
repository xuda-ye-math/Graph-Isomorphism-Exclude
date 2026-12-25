module

public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIReduce.Vector.Affine.Induced.Solver

@[expose] public section

/-!
# Inputs of the two simple affine branches

The principal branch receives a pair of visible vectors before the
original input. The other branch uses the input as it stands, with a
proof that the displacement admits no origin.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.Quartic

structure LinearCase (i : ℕ) extends Leaf i where
  v : M.V
  w : M.V

structure NonprincipalCase (i : ℕ) extends Leaf i where
  noOrigin : ¬ Principal M.action x.f

def LinearCase.packet {i : ℕ} (z : LinearCase i) :=
  Driver.frame (Elimination.row z.M.coords.tests z.v) ++
    (Driver.frame (Elimination.row z.M.coords.tests z.w) ++ z.input)

variable {a : ℕ} (i : ℕ) (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def PrincipalRoutine := Routine (fun z : LinearCase i => z.d) (fun z => z.cap)
  LinearCase.packet (fun z => Solvable.reply z.u
    (z.M.linear E (H z.d) (z.d+2+Nat.clog 2 z.N) z.hs z.hn z.v z.w).answer)

def NonprincipalRoutine := Routine (fun z : NonprincipalCase i => z.d) (fun z => z.cap)
  (fun z => z.input) (fun z => Solvable.reply z.u
    (z.x.nonprincipal E (H z.d) z.hs z.noOrigin).1.answer)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
