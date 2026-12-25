module

public import GIReduce.Vector.Affine.Descent.Leaf

@[expose] public section

/-!
# Structural charge of the nonprincipal dispatch

Count the scan rounds, the section steps, and one terminal invocation.
The bit complexity of that invocation is accounted for separately by
the compiled perfect-section subroutine or the translation formula.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.Faithful GI.Faithful.Inflated GI.Tables

variable {p d i N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M)
    (hs : M.action.Simple) (ho : ¬ Principal M.action x.f)

def charge := (x.first hs ho).rounds + (x.first hs ho).steps + 1

theorem charge_bound (h : M.Envelope i N) :
    charge x hs ho ≤ projectedCap d N ^ 26 := by
  have hp : 4 ≤ N := (by decide : 4 ≤ 16).trans h.large
  have hn : 0 < N := by omega
  have h2 : Fintype.card P ^ 2 ≤ N ^ 12 :=
    (Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul N 6 2).symm
  have hr := (x.first hs ho).length.trans h2
  have ht := (x.first hs ho).bound.trans (Nat.mul_le_mul hr (Nat.add_le_add_right h2 1))
  rw [Nat.mul_add, Nat.mul_one, ← pow_add, show (12:ℕ) + 12 = 24 from rfl] at ht
  have hx : N ^ 12 ≤ N ^ 24 := Nat.pow_le_pow_right hn (by decide)
  have hy : 1 ≤ N ^ 24 := Nat.one_le_pow _ _ hn
  have hz : N ≤ projectedCap d N := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  calc
    charge x hs ho ≤ 4 * N ^ 24 := by unfold charge; omega
    _ ≤ N * N ^ 24 := Nat.mul_le_mul_right _ hp
    _ = N ^ 25 := (pow_succ' _ _).symm
    _ ≤ N ^ 26 := Nat.pow_le_pow_right hn (by decide)
    _ ≤ projectedCap d N ^ 26 := Nat.pow_le_pow_left hz _

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
