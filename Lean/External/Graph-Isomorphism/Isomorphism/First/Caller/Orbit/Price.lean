module

public import Isomorphism.First.Caller.Orbit.Finish

@[expose] public section

/-!
# Adding the linear number of orbit visits

The common input bound is the packet length plus local work and the
total size of the actual request log. It dominates the row count and
the seventh power needed to encode an accumulator.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

theorem ordered (n : ℕ) : (List.finRange n).map Fin.val =
    List.range' 0 (List.finRange n).length := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem price {N b n z e t : ℕ} (A F : ℕ) (he : 7 ≤ e)
    (hb : b+2 ≤ N) (hn : n ≤ b) (hz : z ≤ N^7) :
    1+(1+(30*b+17)+A*(b+2)^t)+
      (1+((F*N^e+1)*n+1)+(1+(2*n+2*b+3)+(32*z+12))) ≤
      (A+F+110)*N^max t (e+1) := by
  have hN : 0 < N := by omega
  have hu := scale (A := A) hb hN (le_max_left t (e+1))
  have hg := Nat.mul_le_mul_left (F*N^e) (show n ≤ N by omega)
  rw [Nat.mul_assoc F _ N,← Nat.pow_succ,Nat.succ_eq_add_one] at hg
  have hf := hg.trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_right hN (le_max_right t (e+1))))
  have hk := hz.trans (Nat.pow_le_pow_right hN (show 7 ≤ max t (e+1) by omega))
  have hq := Nat.le_self_pow (by omega : max t (e+1) ≠ 0) N
  rw [Nat.add_mul (F*N^e),Nat.one_mul,Nat.add_mul (A+F),Nat.add_mul A]
  omega

variable {deg k a : ℕ} {r : Rates} {M : Services r a}
    (S : Seed) (L : Resolver deg k M) (B : Meet deg k r)

def bound := max S.b (exponent L B + 1)
def coefficient := S.A (bankStart deg+30) + factor L B + 110

end GI.Graph.FirstPlans.Frame.Orbits
