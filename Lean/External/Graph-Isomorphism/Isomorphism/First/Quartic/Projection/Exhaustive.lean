module

public import Isomorphism.First.Quartic.Projection.Count
public import Isomorphism.First.Quartic.Projection.Dispatch
public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# Exhaustive projection on the bit machine

The reserve is expanded in front of the request and consumed by the
second formula. Its size is paid for by the original enumeration charge.
This running time holds for every top packet, independently of whether
the early size test would send that packet to this branch.
-/

noncomputable section

namespace GI.RAM.QuarticProjection

open GI.Faithful First ShortRead.Second

def enter := Level.compile before

def finish := Level.compile compute

def exhaustiveCode (k : ℕ) : Program :=
  .seq (enter.code (k+3)) (.seq Cap.power (finish.code (k+3)))

def commonPower := max enter.b (max 2 finish.b)

def coefficient := (34 + enter.A + finish.A) * 68^commonPower

theorem exhaustive_run (k d N : ℕ) (t : TopQuestion d) (s : State)
    (h : t.measure ≤ N) (hs : Clean k s) :
    RunsTo (exhaustiveCode k) (s.set 0 (project N t)) (s.set 0 (answer t t.exhaustive))
      (coefficient * (N+2+d+t.exhaustiveCharge)^(8*commonPower)) := by
  let x : Job := ⟨d,N,t⟩
  let n := N+2+d+t.exhaustiveCharge
  let u := 68*n^8
  have hp : 0 < n := by unfold n; omega
  have hu : 0 < u := Nat.mul_pos (by decide) (Nat.pow_pos hp)
  have hn : n ≤ n^8 := Nat.le_self_pow (by decide) _
  have hl : (input x).length ≤ 2*n := (project_size t h).trans (by unfold n; omega)
  have hw : 2^exponent x.t ≤ 64*n^8 := (reserve t).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((charge_limit t).trans (Nat.le_add_left _ _)) _))
  have hh (w : Bits) : high (k+3) (s.set 0 w) := fun i hi =>
    (s.set_other (by omega : i ≠ 0) _).trans (hs i (.inr (by omega)))
  have p := (enter.run (k+3) x _ (hh (input x)) (State.set_here ..)).mono
    (Cap.scale (show (input x).length + 1 ≤ u by unfold u; omega) hu
      (show enter.b ≤ commonPower from le_max_left _ _))
  have a := (Cap.power_run (exponent x.t) (input x) (s.set 0 (initial x))
    (State.set_here ..) (hs 2 (.inl (by decide))) (hs 3 (.inl (by decide)))
    (hs 4 (.inl (by decide)))).mono
    (Cap.scale (show 2^exponent x.t + 1 ≤ u by unfold u; omega) hu
      (show 2 ≤ commonPower by unfold commonPower; omega))
  have b := (finish.run (k+3) x _ (hh (expanded x)) (State.set_here ..)).mono
    (Cap.scale (show (expanded x).length + 1 ≤ u by
      rw [expanded, List.length_append, Codec.nat_length]
      unfold u
      omega) hu (show finish.b ≤ commonPower by unfold commonPower; omega))
  rw [State.set_set] at p a b
  refine (p.seq (a.seq b)).mono ?_
  change _ ≤ coefficient * n^(8*commonPower)
  rw [coefficient, Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow, Nat.add_mul, Nat.add_mul]
  rw [show 68*n^8 = u from rfl]
  have hv : 0 < u^commonPower := Nat.pow_pos hu
  omega

def exhaustive (k : ℕ) : Exhaustive k where
  code := exhaustiveCode k
  A := coefficient
  b := 8*commonPower
  run := exhaustive_run k

end GI.RAM.QuarticProjection
