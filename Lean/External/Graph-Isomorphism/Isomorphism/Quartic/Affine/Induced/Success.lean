module

public import Isomorphism.Quartic.Affine.Induced.Ending
public import Isomorphism.Quartic.Affine.Digit.Interface

@[expose] public section

/-!
# Preparing the residual scalar equation

The witness from the projective problem is removed on the right.
The restart uses the original affine numbering and reduces the
stabilizer list before its first iteration.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {A : Frame.Images} {E : Short.Engine} {a i : ℕ}

abbrev first (A : Frame.Images) (E : Short.Engine) (z : Principal.Final a i) :=
  (A.transport z.C z.v z.w E).1

def pending (A : Frame.Images) (E : Short.Engine) (z : Principal.Final a i) :=
  Driver.frame z.input ++ Solvable.reply z.u (first A E z)

theorem empty (z : Principal.Final a i) (h : first A E z = none) :
    (ending A E a i).output z = [false] := by
  have aux (q : Option (GeneratorCoset z.M.G)) (hq : answers q = z.C.projective z.v z.w)
      (e : q = none) :
      Solvable.reply z.u (z.C.adjust z.v z.w E z.hs q hq).answer = [false] := by
    subst q
    rfl
  exact aux _ (A.transport_exact z.C z.v z.w E) h

structure Success (A : Frame.Images) (E : Short.Engine) (a i : ℕ) where
  z : Principal.Final a i
  b : GeneratorCoset z.M.G
  hb : first A E z = some b

namespace Success

variable (s : Success A E a i)

theorem solutions : s.b.solutions = s.z.C.projective s.z.v s.z.w := by
  have h : answers (first A E s.z) = _ := A.transport_exact s.z.C s.z.v s.z.w E
  rw [s.hb] at h
  exact h

def digit : Digit.Case i where
  toLeaf := s.z.toLeaf
  r := s.z.C.last
  v := s.z.v
  T := s.z.C.residual s.z.v s.z.w s.b s.solutions
  short := s.z.M.domain.reduce_bound _

def keep := Codec.nat.put s.z.m ++ (Codec.permutation s.z.m).put (s.z.u s.b.rep)

theorem answer : (ending A E a i).output s.z = Solvable.reply s.z.u
    (Dispatch.Result.shift (MonoidHom.id _) s.b.rep (s.digit.T.run E s.z.hs).answer) := by
  have aux (q : Option (GeneratorCoset s.z.M.G))
      (hq : answers q = s.z.C.projective s.z.v s.z.w) (e : q = some s.b) :
      (s.z.C.adjust s.z.v s.z.w E s.z.hs q hq).answer =
        Dispatch.Result.shift (MonoidHom.id _) s.b.rep (s.digit.T.run E s.z.hs).answer := by
    subst q
    rfl
  exact congrArg (Solvable.reply s.z.u) (aux _ (A.transport_exact s.z.C s.z.v s.z.w E) s.hb)

end Success
end GI.RAM.First.Quartic.Inflation.Affine.Induced
