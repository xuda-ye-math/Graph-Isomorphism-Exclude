module

public import Isomorphism.First.Caller.Listed.Core

@[expose] public section

/-!
# Linking the stack encoder, traversal and merger

The two closed bit routines use a renamed scratch bank. The local
query block sees exactly the restored frame. The polynomial charge
depends on the complete query trace, the number of listed lifts and
the size of the aligned raw matrix.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates} (P : Packer) (S : Seed)
    (B : Orbits.Meet (deg+20) k r) (M : Merger)

def scratch (deg : ℕ) := 30+(deg+12)

def closed (deg : ℕ) (p : ℕ → Program) :=
  First.relocate 0 (scratch deg) (p (scratch deg+30))

def program := Block.seq (.basic (closed deg P.program))
  (.seq (core S B) (.basic (closed deg M.program)))

def coefficient := P.A (scratch deg+30)*19^P.b+(trialFactor S B+200)+M.A (scratch deg+30)*19^M.b+2

def exponent := max P.b (max (trialPower S B+1) M.b)

theorem closed_run {s : State} (hs : (localPort (deg+12)).prepared d s)
    (p : ℕ → Program) {x y : Bits} {c : ℕ}
    (run : ∀ u, First.low u → First.high (scratch deg+30) u →
      RunsTo (p (scratch deg+30)) (u.set 0 x) (u.set 0 y) c) :
    RunsTo (closed deg p) (s.set 0 x) (s.set 0 y) c := by
  have ht := First.relocate_run 0 (scratch deg) _ _ _ _ run (s.set 0 x) (State.set_here ..)
    (by
      intro i hi
      rw [State.set_other _ (by unfold scratch at hi; omega)]
      exact hs.1 i (.inr hi)) (by unfold scratch; omega)
  rw [State.set_set] at ht
  exact ht

theorem overhead {a b x N e : ℕ} (hx : x ≤ 19*N) (hN : 0 < N) (hb : b ≤ e) :
    a*x^b ≤ a*19^b*N^e := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left hx b).trans
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hb)

theorem price {p m t N : ℕ} (hp : p ≤ N) (hm : m ≤ N) (ht : t ≤ N) (hN : 0 < N) :
    1+P.A (scratch deg+30)*(16+p+m+t)^P.b+
      (1+coreFee S B N+M.A (scratch deg+30)*(16+p+m)^M.b) ≤
      coefficient P S B M * N^exponent P S B M := by
  let e := exponent P S B M
  have h₁ := overhead (a := P.A (scratch deg+30)) (show 16+p+m+t ≤ 19*N by omega) hN
    (show P.b ≤ e by unfold e exponent; omega)
  have h₂ := overhead (a := M.A (scratch deg+30)) (show 16+p+m ≤ 19*N by omega) hN
    (show M.b ≤ e by unfold e exponent; omega)
  have h₃ := Nat.mul_le_mul_left (trialFactor S B+200) (Nat.pow_le_pow_right hN
    (show trialPower S B+1 ≤ e by unfold e exponent; omega))
  have h₄ := Nat.one_le_pow e N hN
  change _ ≤ coefficient P S B M * N^e
  rw [coefficient,Nat.add_mul,Nat.add_mul,Nat.add_mul,coreFee]
  omega

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
