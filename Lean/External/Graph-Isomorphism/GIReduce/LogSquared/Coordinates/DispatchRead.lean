module

public import GIReduce.LogSquared.Coordinates.PolarRead
public import GITheory.LogSquared.Models.MatrixCover

@[expose] public section

/-! # Read out the winning matrix comparison and keep its ordered family -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] {u : List T}
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (D : Inputs Q)
    (c : CoverFacts) (main : GI.CFSG)

def select {b : Parameter} {F : Type} [Field F] [Finite F] [DecidableEq F]
    (hu : ∀ x, x ∈ u) (hb : Fits u.length b) (s : CoverTable F) (hf : Nat.card F = b.p^b.a)
    (t : Tag F b.m) (ht : Eligible b t) (h : ScalarModel hu s b t)
    (hp : (b.p : K) ≠ 0) (r : F →+ ZMod b.p) (hr : r 1 = 1) : Output Q := by
  let _ : Fintype F := Fintype.ofList s.rows s.all
  have : Fact b.p.Prime := ⟨hb.2.1⟩
  have : CharP F b.p := charP_of_card_eq_prime_pow
    (show Fintype.card F = b.p^b.a by rwa [← Nat.card_eq_fintype_card])
  have hm := hb.1
  have ha := hb.2.2.1
  let _ := ZMod.algebra F b.p
  let l : Dual (ZMod b.p) F := r.toZModLinearMap b.p
  cases t with
  | sl =>
    exact linearAt hJ hi hd hp D c hm h.1.winner (special s b.m) l hr
  | sp =>
    change b.m = 2*(b.m/2) at ht
    exact symplectic hJ hi hd hp D c main s hf ha (by omega)
      h.1.winner (spTable s (b.m/2))
  | su =>
    change b.a = (b.a/2)*2 at ht
    have hq : Nat.card F = (b.p^(b.a/2))^2 := by rw [← pow_mul,← ht,hf]
    exact unitary hJ hi hd hp D c main s hq (by omega) hm
      h.1.winner (suTable s b.m (b.p^(b.a/2)))
  | quad A =>
    exact orthogonal hJ hi hd hp D main A hm ht h.1.winner s l hr

end Readout

end GI.LogSquared.Coordinates.Native
end
