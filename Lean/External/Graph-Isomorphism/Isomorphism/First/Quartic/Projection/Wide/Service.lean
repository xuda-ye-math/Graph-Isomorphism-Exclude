module

public import Isomorphism.First.Quartic.Projection.Unlisted
public import GIReduce.Bound.Cyclic.Wide

@[expose] public section

/-!
# Projection beyond the small power quotients

The residual procedure receives the same capped packet as the bounded
power search. A single formula compiler suffices for the test and for
rewriting the packet before the ordinary projection.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula ShortRead.Second

structure WideProgram (k : ℕ) {i : ℕ} (W : ∀ d, 5 ≤ d → WideQuotient d i) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := (W d hd).run N t h
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (A * (projectedCap d N+2+d+z.2)^b)

namespace Wide

def input : Context Job := ⟨Unit, fun _ x => capped x.N x.t⟩

theorem size {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N) :
    (capped N t).length ≤ 3*projectedCap d N+2+d := by
  rw [capped, List.length_append, Codec.nat_length]
  have hp : N ≤ projectedCap d N := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hl := project_size t h
  omega

theorem write {out : Job → Bits} (k : ℕ) (w : Word input out) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d) (s : State),
      t.measure ≤ N → Clean k s →
      RunsTo p (s.set 0 (capped N t)) (s.set 0 (out ⟨d,N,t⟩)) (A*(projectedCap d N+2+d)^b) := by
  obtain ⟨p, _, ⟨A,b,price⟩, run⟩ := w.assign (fun _ => 0) (dst := 0) (base := 33+k)
    (by intros; omega) (by omega)
  refine ⟨p,A*3^b,b,?_⟩
  intro d N t s ht hc
  have hl := size t ht
  have r := run (s.set 0 (capped N t)) ⟨d,N,t⟩ (3*projectedCap d N+2+d)
    (fun _ => State.set_here ..) (fun _ => hl) (by rw [State.set_here]; exact hl)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hc i (.inr hi)))
  rw [State.set_set] at r
  refine r.mono ((price _).trans ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Wide
end GI.RAM.QuarticProjection
