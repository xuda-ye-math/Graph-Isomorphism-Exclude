module

public import Isomorphism.First.Quartic.Projection.Cyclic.Compile
public import Isomorphism.First.Quartic.Projection.Cap

@[expose] public section

/-!
# Running the cyclic test without a precomputed cap

The cap can be generated on the machine from the ordinary projection
word and the public degree register. The resulting estimate uses only
the degree and the original size bound. It applies to this arm under
its cyclic index hypothesis.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula First ShortRead.Second

theorem price (A b N d : ℕ) :
    A*(projectedCap d N+2+d)^b ≤ Budget A b b N d := by
  have hf : d < (Scales.mk d).F := Nat.lt_two_pow_self.trans_le (Scales.mk d).W_le_F
  have h : projectedCap d N+2+d ≤ (Scales.mk d).F*(N+2) := by
    rw [projectedCap,Nat.mul_add]
    omega
  refine (Nat.mul_le_mul_left A (Nat.pow_le_pow_left h b)).trans_eq ?_
  rw [Nat.mul_pow,← Nat.mul_assoc,Budget,Scales.F,← Nat.pow_mul]
  rw [Nat.mul_comm (d * loglogUp d) b,← Nat.mul_assoc b]

theorem execute (k : ℕ) (w : Word ports output) :
    ∃ (p : Program) (A b : ℕ), 0 < A ∧
      ∀ d N (t : TopQuestion d), FitsPowers N t →
      ∀ s : State, s.reg 26 = Codec.nat.put d → Clean k s →
      RunsTo p (s.set 0 (ShortRead.Second.project N t)) (s.set 0 (answer t t.byPowers))
        (Budget A b b N d) := by
  obtain ⟨p,A,b,first⟩ := pay_cap k
  obtain ⟨q,C,f,last⟩ := compile k w
  refine ⟨.seq p q,1+A+C,max b f,by omega,?_⟩
  intro d N t h s hd hc
  let u := projectedCap d N+2+d
  have hu : 0 < u := by unfold u; omega
  have y := (first d N t s h.1 hd hc).mono (Cap.scale (le_refl u) hu (le_max_left b f))
  have z := (last d N t h s hc).mono (Cap.scale (le_refl u) hu (le_max_right b f))
  refine (y.seq z).mono (le_trans ?_ (price (1+A+C) (max b f) N d))
  change 1 + A*u^(max b f) + C*u^(max b f) ≤ (1+A+C)*u^(max b f)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have ht := Nat.one_le_pow (max b f) u hu
  omega

end GI.RAM.QuarticProjection.Cyclic
