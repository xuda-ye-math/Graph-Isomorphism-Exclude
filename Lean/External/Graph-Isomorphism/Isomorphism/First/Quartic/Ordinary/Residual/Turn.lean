module

public import Isomorphism.First.Quartic.Ordinary.Residual.Input
public import Isomorphism.First.Quartic.Ordinary.Residual.Observe
public import Isomorphism.First.Quartic.Ordinary.Suspension.Program
public import Isomorphism.First.Quartic.Ordinary.Tape.Program
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# A complete replay turn on the bit machine

Unwind the reply history, form the measured root and interpret the
mixed block. Each visited node is paid at the same polynomial rate.
The exponent in the visit bound is independent of the input.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

def turn (k : ℕ) (B : Block) :=
  Program.seq (reverseTape k) (.seq (Source.prepare.code (3+k)) (program k B))

def turnCost (k : ℕ) (B : Block) (e a t N : ℕ) :=
  1 + 17*N + (1 + Source.prepare.A * (N+1)^Source.prepare.b +
    A k B * (2 + (18+2*N) + N + (16+N)^e * (a * (16+2*N)^t))^b)

theorem turn_poly (k : ℕ) (B : Block) (e a t : ℕ) : Poly (turnCost k B e a t) := by
  have twice := (Poly.const 2).mul Poly.input
  have size := (Poly.const 18).add twice
  have measure := (Poly.const 16).add Poly.input
  have scope := (Poly.const 16).add twice
  have first := (Poly.const 1).add ((Poly.const 17).mul Poly.input)
  have prep := (Poly.const 1).add ((Poly.const Source.prepare.A).mul
    (First.Stage.power (Poly.input.add (Poly.const 1)) Source.prepare.b))
  have n := (First.Stage.power measure e).mul ((Poly.const a).mul (First.Stage.power scope t))
  exact first.add (prep.add ((Poly.const (A k B)).mul (First.Stage.power
    ((((Poly.const 2).add size).add Poly.input).add n) b)))

theorem turn_bound (k : ℕ) (B : Block) (e a t : ℕ) :
    ∃ c r : ℕ, ∀ N, 1 ≤ N → turnCost k B e a t N ≤ c * N^r := by
  obtain ⟨c,r,h⟩ := turn_poly k B e a t
  refine ⟨c*2^r,r,fun N hN => (h N).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

variable {k d n : ℕ} {B : Block} {l : List (Bits × Bits)} {v out y : Bits}

theorem turn_run (x : Source) (e a t cost : ℕ)
    (trace : Trace k d B x.root y l n)
    (paid : n ≤ (16 + x.payload.length)^e *
      (a * (2 + d + (16 + x.payload.length) + x.input.length + cost)^t))
    (seen : Seen v out (false :: x.input) l y)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put d) :
    RunsTo (turn k B) (s.set 0 v) (s.set 0 out) (turnCost k B e a t (2+d+cost+v.length)) := by
  obtain ⟨pre,rest,hl,hv,ho⟩ := seen
  rw [hl] at trace
  rw [hv,ho]
  let w := history (false :: x.input) pre
  let N := 2+d+cost+w.length
  have h₀ : x.input.length + (tape pre).length ≤ w.length := tape_length _ _
  have h₁ : x.input.length ≤ N := by unfold N; omega
  have h₂ : (tape pre).length ≤ N := by unfold N; omega
  have h₃ : x.root.length ≤ 18 + 2*N := x.root_length.trans (by omega)
  have h₄ : 16 + x.payload.length ≤ 16 + N := x.visible.trans (by omega)
  have h₅ : 2 + d + (16 + x.payload.length) + x.input.length + cost ≤ 16 + 2*N := by
    have := x.visible
    unfold N
    omega
  have hn := paid.trans (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ _)))
  have head := reverseTape_linear k s hs x.input pre
  have init := x.run k s hs pre
  have run := trace.run s hs hd
  refine (head.seq (init.seq run)).mono ?_
  unfold turnCost
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show w.length ≤ N from Nat.le_add_left _ _)) _)
    (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right h₁ _) _)) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h₃ _) h₂) hn) _)))

end GI.Quartic.OrdinaryRAM
