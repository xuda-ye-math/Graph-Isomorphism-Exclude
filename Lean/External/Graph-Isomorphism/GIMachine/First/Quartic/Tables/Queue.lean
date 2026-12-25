module

public import GIMachine.First.Quartic.Tables.Load

@[expose] public section

/-!
# Uniform entry program for the orbit sweep

The cost polynomial also bounds each framed subproblem, since the
entire queue is written once before visiting its first member.
-/

namespace GI.RAM.First.Quartic.Tables

open Affine.Upper Formula

structure Loader where
  program : ℕ → Program
  fee : ℕ → ℕ
  polynomial : Poly fee
  run : ∀ b (s : State), s.reg 0 = [] → s.reg 1 = [] → high b s →
    ∀ (y : Batch) N, y.input.length ≤ N →
      RunsTo (program b) (s.set 0 y.input) (queued b s y.pending y.initial) (fee N)
  visit : ∀ (y : Batch) N, y.input.length ≤ N → ∀ i, (y.visit i).length ≤ fee N

theorem loader_exists : Nonempty Loader := by
  obtain ⟨P,A,e,run⟩ := Batch.transform.program
  let fee := fun n => A * (n+1)^e
  let size := fun n => n + fee n
  have hh : Poly fee := ⟨A,e,fun _ => le_rfl⟩
  have hs : Poly size := Poly.input.add hh
  have bound (y : Batch) (n : ℕ) (hn : y.input.length ≤ n) : y.output.length ≤ size n := by
    have h := Driver.register_length (run 0 y ⟨fun _ => [],fun _ => false⟩ (fun _ _ => rfl)) 0
    rw [State.set_here,State.set_here] at h
    exact h.trans (Nat.add_le_add hn (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hn _) _)))
  refine ⟨⟨fun b => .seq (P b) (load b),_,(((Poly.const 1).add hh).add
    (((Poly.const 26).mul hs).add (Poly.const 11))),?_,?_⟩⟩
  · intro b s h₀ h₁ room y n hn
    have hi := y.initial_le.trans (bound y n hn)
    have hp := y.pending_le.trans (bound y n hn)
    have price : A * (y.input.length+1)^e ≤ fee n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn _) _)
    exact ((run b y s room).seq (load_run b s h₀ h₁ room y.pending y.initial)).mono (by omega)
  intro y n hn i
  exact (y.visit_le i).trans ((bound y n hn).trans (by omega))

noncomputable def loader : Loader := loader_exists.some

end GI.RAM.First.Quartic.Tables
