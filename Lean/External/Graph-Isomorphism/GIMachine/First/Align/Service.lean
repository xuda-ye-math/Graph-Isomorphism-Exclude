module

public import GIMachine.First.Layout
public import GIMachine.Graph.Rooted.Formula.Arithmetic

@[expose] public section

/-!
# Using a verified one-register program inside a word expression

The program is relocated to the current temporary register. Its own
time bound controls the length of the computed result and hence the
additional price of writing that result into the expression output.
-/

namespace GI.RAM.First.Align

open Formula

theorem poly_pow {b : ℕ → ℕ} (hb : Poly b) (e : ℕ) : Poly (fun t => b t ^ e) := by
  obtain ⟨A,k,h⟩ := hb
  refine ⟨A^e,k*e,fun n => ?_⟩
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (h n) _

variable {α : Type} {Γ : Context α} {u v : α → Bits}

theorem service (P : ℕ → Program) (fee : ℕ → ℕ → ℕ) (poly : ∀ k, Poly (fee k))
    (run : ∀ k a t, (u a).length ≤ t → ∀ s, low s → high k s →
      RunsTo (P k) (s.set 0 (u a)) (s.set 0 (v a)) (fee k t))
    (hu : Word Γ u) : Word Γ v := by
  suffices h : Word Γ (fun a => (v a).reverse) from
    h.reverse.congr (fun _ => List.reverse_reverse _)
  apply hu.stage
  intro L
  let k := L.base+1
  have hp := poly (k+30)
  refine ⟨.seq (First.relocate L.base k (P (k+30))) (transfer L.base L.dst),
    _,hp.add (((Poly.const 5).mul (Poly.input.add hp)).add (Poly.const 2)),?_⟩
  intro s a t ready le
  have stage := First.relocate_run L.base k _ _ _ _ (run (k+30) a t le)
    (s.set L.base (u a)) (State.set_here ..) (ready.next _).free (Nat.lt_succ_self _)
  rw [State.set_set] at stage
  have length := Driver.register_length stage L.base
  rw [State.set_here,State.set_here] at length
  have h := stage.seq (transfer_exec _ L.output.ne' _ (State.set_here ..)).within
  rw [State.set_set,s.set_eq (ready.free _ le_rfl),State.set_other _ L.output.ne] at h
  exact h.mono (by omega)

end GI.RAM.First.Align
