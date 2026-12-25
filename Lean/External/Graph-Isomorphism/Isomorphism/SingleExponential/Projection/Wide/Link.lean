module

public import Isomorphism.SingleExponential.Projection.Wide.Iterate

@[expose] public section

/-!
# Combining the ordinary solver and affine return

The exponent and coefficient are independent of the input and of
the degree parameter. The affine fee is nonnegative, so the same
bound absorbs the suspended question and the ordinary answer.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Sweep

open GI.Faithful ShortRead.Second

open GI.RAM.QuarticProjection.Wide (increase)
open GI.SingleExponential.Inflation (reserve ordinary ordinary_good sweepFee)

variable {main : GI.CFSG.Factors} {k i e : ℕ} {A : ∀ d, Inflated.AffineSolver d i}

theorem link (O : Inflation.PlainProgram main (k+1) i e A) :
    Nonempty (ProgramOnSaved main k i e A) := by
  obtain ⟨p,C,b,first⟩ := entry O
  obtain ⟨q,D,l,last⟩ := back k sweep
  let r := max b 1
  let f := max l 1
  refine ⟨⟨.seq p q,C+1+D*(C+4)^f,r*f,?_⟩⟩
  intro d hd N t h s hs hc
  have hh := h
  let z := ordinary main hd (t.plain_small hh) t.plain_empty (A d) e
  have hz : t.plain.Good z.1 :=
    ordinary_good main hd (t.plain_small hh) t.plain_empty (A d) e
  let x : Trial := ⟨d,N,t,hh.1,z.1,hz⟩
  let n := reserve d N+2+d+(z.2+sweepFee hz.1)
  let v := n^r
  let m := (C+3)*v
  have hn : 0 < n := by unfold n; omega
  have hv : n ≤ v := Nat.le_self_pow (by unfold r; omega) _
  have hu : 0 < v := hn.trans_le hv
  have h₁ := (first d hd N t hh s hs hc).mono (increase hn
    (show reserve d N+2+d+z.2 ≤ n by unfold n; omega)
    (show b ≤ r from le_max_left _ _))
  have hl : (capped N t).length ≤ 3*v := (size t hh.1).trans (by unfold n at hv; omega)
  have hm : (capped N t).length ≤ m := by unfold m; rw [Nat.add_mul]; omega
  have hy : (answer t.plain z.1).length ≤ m := by
    have he := Driver.register_length h₁ 0
    rw [State.set_here,State.set_here] at he
    change (answer t.plain z.1).length ≤ (capped N t).length+C*v at he
    unfold m
    rw [Nat.add_mul]
    omega
  have h₃ : m+1 ≤ (C+4)*v := by unfold m; rw [Nat.add_mul,Nat.add_mul]; omega
  have h₂ := (last x s m hc hm hy).mono
    (increase (show 0 < (C+4)*v from Nat.mul_pos (by omega) hu) h₃ (show l ≤ f from le_max_left _ _))
  refine (h₁.seq h₂).mono ?_
  change 1+C*v+D*((C+4)*v)^f ≤ (C+1+D*(C+4)^f)*n^(r*f)
  rw [Nat.mul_pow, Nat.pow_mul, Nat.add_mul, Nat.mul_assoc D]
  have hz' : 0 < v^f := Nat.pow_pos hu
  have hc' := Nat.mul_le_mul_left C (show v ≤ v^f from Nat.le_self_pow (by unfold f; omega) _)
  rw [Nat.add_mul C, Nat.one_mul]
  change _ ≤ C*v^f+v^f+D*((C+4)^f*v^f)
  omega

end GI.RAM.QuarticProjection.SingleExponential.Sweep
