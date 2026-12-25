module

public import Isomorphism.First.Quartic.Projection.Wide.Plain
public import Isomorphism.First.Quartic.Projection.Wide.Dispatch
public import Isomorphism.First.Quartic.Projection.Ordinary
public import GIMachine.Copy

@[expose] public section

/-!
# Calling the ordinary solver with a suspended packet

Register `33 + k` holds the original capped question until the affine
sweep has consumed the reply. The caller and callee operate on disjoint
scratch space during the ordinary call.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful ShortRead.Second

variable {k i e : ℕ} {A : ∀ d, 5 ≤ d → OrdinaryProjection d i}

theorem save (s : State) (w : Bits) (hc : Clean k s) :
    RunsTo (copy 0 (33+k) 1) (s.set 0 w) ((s.set (33+k) w).set 0 w)
      (13*w.length+3) := by
  have r := copy_exec (s.set 0 w) (show 0 ≠ 33+k by omega) (show 0 ≠ 1 by decide)
    (by omega) ((s.set_other (by decide : 1 ≠ 0) _).trans (hc 1 (.inl (by decide))))
  rw [State.set_here, State.set_other _ (by omega : 33+k ≠ 0),
    hc _ (.inr le_rfl), List.append_nil, State.swap_set _ (by omega : 0 ≠ 33+k)] at r
  exact r.within

theorem reserved {s : State} (hc : Clean k s) (w : Bits) : Clean (k+1) (s.set (33+k) w) :=
  fun j hj => (s.set_other (by omega : j ≠ 33+k) _).trans (hc j (by omega))

theorem entry (O : OrdinaryProgram (k+1) e A) :
    ∃ (p : Program) (C b : ℕ), ∀ d (hd : 5 ≤ d) N (t : TopQuestion d)
      (h : SmallIndex i N t) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
      let z := (A d hd).solve e (N^13) t.plain (t.plain_small h) t.plain_empty
      RunsTo p (s.set 0 (capped N t)) ((s.set (33+k) (capped N t)).set 0 (answer t.plain z.1))
        (C*(projectedCap d N+2+d+z.2)^b) := by
  obtain ⟨p,C,b,run⟩ := write (k+1) ordinary_word
  let r := max b (max 1 O.b)
  refine ⟨.seq (copy 0 (33+k) 1) (.seq p O.code),(18+C+O.C)*3^r,13*r,?_⟩
  intro d hd N t h s hs hc
  let z := (A d hd).solve e (N^13) t.plain (t.plain_small h) t.plain_empty
  let n := projectedCap d N+2+d+z.2
  let u := 3*n^13
  let w := capped N t
  have hn : 0 < n := by unfold n; omega
  have hu : 0 < u := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  have hh : n ≤ n^13 := Nat.le_self_pow (by decide) _
  have he : N ≤ n := (show N ≤ projectedCap d N from
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos).trans (by unfold n; omega)
  have hf := Nat.pow_le_pow_left he 13
  have hl : w.length ≤ u := (size t h.1).trans (by unfold u n at *; omega)
  have ht := reserved hc w
  have p₀ := save s w hc
  have p₁ := (run d N t (s.set (33+k) w) h.1 ht).mono
    (increase hu (by unfold u n at *; omega) (show b ≤ r from le_max_left _ _))
  have p₂ := (O.run d hd (N^13) t.plain (t.plain_small h) t.plain_empty (s.set (33+k) w)
    ((s.set_other (by omega : 26 ≠ 33+k) _).trans hs) ht).mono
    (increase hu (show N^13+2+d+z.2 ≤ u by unfold u n at *; omega)
      (show O.b ≤ r by unfold r; omega))
  refine (p₀.seq (p₁.seq p₂)).mono ?_
  change _ ≤ (18+C+O.C)*3^r*n^(13*r)
  rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow, Nat.add_mul, Nat.add_mul]
  change _ ≤ 18*u^r+C*u^r+O.C*u^r
  have hs' : u ≤ u^r := Nat.le_self_pow (by unfold r; omega) _
  omega

end GI.RAM.QuarticProjection.Wide
