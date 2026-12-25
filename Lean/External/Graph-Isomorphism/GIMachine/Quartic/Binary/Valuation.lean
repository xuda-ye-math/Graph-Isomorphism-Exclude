module

public import GIMachine.Quartic.Binary.Division
public import GIReduce.Algebra.Finite.Bezout

@[expose] public section

/-!
# Removing the power of one prime

Test divisibility by successive powers through the logarithm of the
binary input. The valuation fits a unary register of that width.
The complementary factor stays binary. The formulas implement the
definitions on all inputs without needing a factorization.
-/

namespace GI.RAM.Quartic.Binary

open Formula First.Image

variable {α : Type} {Γ : Context α} {r N : α → ℕ}

theorem log (hN : Word Γ (fun a => code (N a))) :
    Num Γ (fun a => Nat.log 2 (N a)) := by
  apply ((width hN).sub (Num.const Γ 1)).congr
  intro a
  by_cases h : N a = 0
  · rw [h,Nat.size_zero,Nat.log_zero_right]
  have lo : Nat.log 2 (N a) < (N a).size := Nat.lt_size.mpr (Nat.pow_log_le_self _ h)
  have hi := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N a))
  omega

theorem exponentAt (hr : Word Γ (fun a => code (r a))) (hN : Word Γ (fun a => code (N a))) :
    Num Γ (fun a => FiniteAlgebra.exponentAt (r a) (N a)) := by
  let w := fun a => Nat.log 2 (N a)
  let u := fun a i => Nat.findGreatest (fun j => r a ^ j ∣ N a) i
  let v := fun a i => ones (u a i)
  have hw : Num Γ w := log hN
  refine Word.iterateFin (v := v) (Word.const Γ []) hw ?_ hw ?_
  · let Δ := (Γ.bindFin w).adjoin (fun z => v z.1 z.2.val)
    have prev : Num Δ (fun z => u z.1 z.2.val) := Word.input Δ none
    have idx := (Num.finIndex Γ w).add (Num.const _ 1)
    have test := dvd (pow (hr.liftFin w) idx) (hN.liftFin w)
    have i := idx.pull (Δ := Δ) id some (fun _ _ => rfl)
    have t := test.pull (Δ := Δ) id some (fun _ _ => rfl)
    apply (t.iteEq (Num.const _ 1) i prev).congr
    intro z
    simp only [id_eq,bit_eq,u,Nat.findGreatest_succ]
  · intro a i hi
    unfold v u
    rw [ones_length]
    exact (Nat.findGreatest_le _).trans hi

theorem complementAt (hr : Word Γ (fun a => code (r a))) (hN : Word Γ (fun a => code (N a))) :
    Word Γ (fun a => code (FiniteAlgebra.complementAt (r a) (N a))) :=
  div hN (pow hr (exponentAt hr hN))

end GI.RAM.Quartic.Binary
