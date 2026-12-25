module

public import Isomorphism.Quartic.Affine.Advance.Cases

@[expose] public section

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

variable {i a : ℕ}

set_option maxHeartbeats 35000 in
def AbelianCase.step (z : AbelianCase i) (a : ℕ) :
    z.M.Advance z.K a (z.d + 2 + Nat.clog 2 z.N) :=
  letI : Nontrivial z.M.V := z.M.dimension_pos_iff.mp z.hn
  z.L.advance (a := a) (R := z.d + 2 + Nat.clog 2 z.N) (z.M.commutant_field z.hs z.hn)

set_option maxHeartbeats 35000 in
def PerfectCase.step (z : PerfectCase i) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) :
    z.M.Advance z.K a (z.d + 2 + Nat.clog 2 z.N) :=
  letI : Nontrivial z.M.V := z.M.dimension_pos_iff.mp z.hn
  z.L.advance (a := a) (R := z.d + 2 + Nat.clog 2 z.N) (z.M.commutant_field z.hs z.hn) z.hs (H z.d)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
