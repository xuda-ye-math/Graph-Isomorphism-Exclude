module

public import GIMachine.Quartic.Affine.Radical.Table
public import GIMachine.Quartic.Affine.Radical.Probes
public import GIMachine.Quartic.Affine.Radical.Determinant

@[expose] public section

/-!
# Evaluating each determinant probe

An arbitrary left multiplication matrix is a linear combination of
basis matrices. The product for the probe is taken in order, so no
commutativity of the input algebra is needed.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module Formula GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p n j : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)) (x : ∀ a, A a)

set_option maxHeartbeats 600000 in
theorem regular_entry (hp : Num Γ p) (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.row (basisTests (b a)) (x a)))
    (i k : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Coeff Γ (fun a => FiniteAlgebra.Radical.regular (b a) (x a) (i a) (k a)) := by
  have hv : Word Γ (fun a => Coeff.finVector (fun t => (b a).repr (x a) t)) :=
    hx.congr fun a => basis_row (b a) (x a)
  have hc := vector_at (hv.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have hr := table_at (Γ := Γ.bindFin n) (n := fun z => n z.1) (p := fun z => p z.1)
    (A := fun z => A z.1) (fun z => b z.1) (hn.liftFin n) (ht.liftFin n)
    Sigma.snd (fun z => i z.1) (fun z => k z.1)
    (Num.finIndex Γ n) (hi.liftFin n) (hk.liftFin n)
  apply (Coeff.sum hp hn (x := fun a t =>
    (b a).repr (x a) t * FiniteAlgebra.Radical.regular (b a) (b a t) (i a) (k a))
    (hc.mul hr (hp.liftFin n))).congr
  intro a
  exact (regular_sum (b a) (x a) (i a) (k a)).symm

theorem regular_word (hp : Num Γ p) (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.row (basisTests (b a)) (x a))) :
    Word Γ (fun a => Coeff.finMatrix (FiniteAlgebra.Radical.regular (b a) (x a))) := by
  apply matrix_word hn hn
  intro β Δ e r hr i k hi hk
  exact regular_entry (fun z => b (e z)) (fun z => x (e z))
    (hp.pull e r hr) (hn.pull e r hr) (ht.pull e r hr) (hx.pull e r hr) i k hi hk

theorem test_value (hp : Num Γ p) (hn : Num Γ n) (hj : Num Γ j)
    (ht : Word Γ (fun a => table (b a)))
    (hx : Word Γ (fun a => Elimination.row (basisTests (b a)) (x a)))
    (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Coeff Γ (fun a => test (b a) (j a) (i a) (x a)) := by
  have l := regular_basis_word b hn ht i hi
  have r := regular_word b x hp hn ht hx
  have h := determinant hp hn (hj.add (Num.const Γ 1)) (Coeff.matrix_mul hp hn l r)
  apply h.congr
  intro a
  rw [← map_mul]
  rfl

end GI.RAM.Quartic.Affine.Radical
