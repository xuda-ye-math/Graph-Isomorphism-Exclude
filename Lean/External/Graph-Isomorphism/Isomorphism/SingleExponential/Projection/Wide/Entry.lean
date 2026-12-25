module

public import Isomorphism.SingleExponential.Projection.Wide.Service
public import Isomorphism.First.Quartic.Projection.Wide.Entry

@[expose] public section

/-!
# Calling the ordinary solver with a suspended packet

Register `33 + k` holds the original capped question until the affine
sweep has consumed the reply. The caller and callee operate on disjoint
scratch space during the ordinary call.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Sweep

open GI.Faithful ShortRead.Second

open GI.RAM.QuarticProjection.Wide (save reserved increase)
open GI.SingleExponential.Inflation (reserve ordinary ordinary_lower)
open GI.SingleExponential (work_pos)

variable {main : GI.CFSG.Factors} {k i e : ℕ} {A : ∀ d, Inflated.AffineSolver d i}

theorem entry (O : Inflation.PlainProgram main (k+1) i e A) :
    ∃ (p : Program) (C b : ℕ), ∀ d (hd : 5 ≤ d) N (t : TopQuestion d)
      (h : SmallIndex i N t) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
      let z := ordinary main hd (t.plain_small h) t.plain_empty (A d) e
      RunsTo p (s.set 0 (capped N t)) ((s.set (33+k) (capped N t)).set 0 (answer t.plain z.1))
        (C*(reserve d N+2+d+z.2)^b) := by
  obtain ⟨p,C,b,run⟩ := write (k+1) plain_word
  let r := max b (max 1 O.b)
  refine ⟨.seq (copy 0 (33+k) 1) (.seq p O.code),(18+C+O.C)*3^r,13*r,?_⟩
  intro d hd N t h s hs hc
  let z := ordinary main hd (t.plain_small h) t.plain_empty (A d) e
  let n := reserve d N+2+d+z.2
  let u := 3*n^13
  let w := capped N t
  have hn : 0 < n := by unfold n; omega
  have hu : 0 < u := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  have hh : n ≤ n^13 := Nat.le_self_pow (by decide) _
  have he : N ≤ n := (show N ≤ reserve d N from
    Nat.le_mul_of_pos_left _ (work_pos d)).trans (by unfold n; omega)
  have hw := ordinary_lower main hd (t.plain_small h) t.plain_empty (A d) e
  change GI.SingleExponential.Inflation.capacity d i (N^13) ≤ z.2 at hw
  have hl : w.length ≤ u := (size t h.1).trans (by unfold u n at *; omega)
  have ht := reserved hc w
  have p₀ := save s w hc
  have p₁ := (run d N t (s.set (33+k) w) h.1 ht).mono
    (increase hu (by unfold u n at *; omega) (show b ≤ r from le_max_left _ _))
  have p₂ := (O.run d hd (N^13) t.plain (t.plain_small h) t.plain_empty (s.set (33+k) w)
    ((s.set_other (by omega : 26 ≠ 33+k) _).trans hs) ht).mono
    (increase hu (show GI.SingleExponential.Inflation.capacity d i (N^13) ≤ u by unfold u n at *; omega)
      (show O.b ≤ r by unfold r; omega))
  refine (p₀.seq (p₁.seq p₂)).mono ?_
  change _ ≤ (18+C+O.C)*3^r*n^(13*r)
  rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow, Nat.add_mul, Nat.add_mul]
  change _ ≤ 18*u^r+C*u^r+O.C*u^r
  have hs' : u ≤ u^r := Nat.le_self_pow (by unfold r; omega) _
  omega

end GI.RAM.QuarticProjection.SingleExponential.Sweep
