module

public import GIMachine.Quartic.Affine.Radical.Step

@[expose] public section

/-!
# The radical algorithm over the prime field

The initial rows form the given basis. Every stage keeps precisely n
rows of width n, including zero rows. The final list spans the
Jacobson radical in the given coordinates.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module Formula GI.FiniteAlgebra

section State

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A)

def state (j : ℕ) := Elimination.rows (basisTests b) (current b j)

theorem state_zero : state b 0 = Coeff.finMatrix (1 : Square n (ZMod p)) := by
  rw [state, current, FiniteAlgebra.Radical.rows, initial_rows]

theorem state_length (j : ℕ) : (state b j).length ≤ Elimination.capacity p n n := by
  simpa only [state, current_length, basisTests_length] using
    Elimination.rows_length (basisTests b) (current b j)

theorem state_final : state b n =
    Elimination.rows (Coordinates.fromBasis b).tests (FiniteAlgebra.Radical.radicalRows b) := by
  rw [state, basisTests, current, FiniteAlgebra.Radical.radicalRows]

end State

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a))

theorem state_step {j : α → ℕ} (hp : Num Γ p) (hn : Num Γ n) (hj : Num Γ j)
    (ht : Word Γ (fun a => table (b a))) (hx : Word Γ (fun a => state (b a) (j a))) :
    Word Γ (fun a => state (b a) (j a+1)) := by
  unfold state at hx ⊢
  exact step b hp hn hj ht hx

set_option maxHeartbeats 600000 in
theorem radicalRows (hp : Num Γ p) (hn : Num Γ n) (ht : Word Γ (fun a => table (b a))) :
    Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (b a)).tests
      (FiniteAlgebra.Radical.radicalRows (b a))) := by
  let v := fun a j => state (b a) j
  have first : Word Γ (fun a => v a 0) :=
    (one_matrix hp hn).congr fun a => (state_zero (b a)).symm
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have hd : Num Δ (fun z => n z.1) := hn.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hl : Num Δ (fun z => p z.1) := hp.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hi : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have hw : Word Δ (fun z => table (b z.1)) :=
    ht.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have old : Word Δ (fun z => v z.1 z.2.val) := Word.input Δ none
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) :=
    state_step (Γ := Δ) (p := fun z => p z.1) (n := fun z => n z.1)
      (A := fun z => A z.1) (fun z => b z.1) hl hd hi hw old
  exact (Word.iterateFin (v := v) first hn next (Elimination.capacity_num hp hn hn)
    (fun a j _ => state_length (b a) j)).congr fun a => state_final (b a)

end GI.RAM.Quartic.Affine.Radical
