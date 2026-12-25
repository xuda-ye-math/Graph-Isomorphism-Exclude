module

public import GIMachine.Quartic.Affine.Nonunit.Field
public import GIMachine.Quartic.Affine.Nonunit.Grow
public import GIMachine.Quartic.Affine.Nonunit.Inspect

@[expose] public section

/-!
# Nonunit search in an arbitrary finite prime-field algebra

The algorithm uses the original basis and the terminal centralizer
basis returned by ordered elimination. Only the proper subfield branch
calls the Frobenius intertwiner procedure.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination
open GI.FiniteAlgebra.Nonunit (terminal commutative degree full_iff)
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {B : α → Type} [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    [∀ a, Nontrivial (B a)] {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a)}

set_option maxHeartbeats 750000 in
theorem Visible.run (h : Visible Γ b) (tw : Twist) :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (out (GI.FiniteAlgebra.Nonunit.run (b a)))) := by
  let S := fun a => terminal (b a)
  let _ : ∀ a, Module.Finite (ZMod (p a)) (B a) := fun a => Module.Finite.of_basis (b a)
  let _ : ∀ a, Finite (B a) := fun a => Module.finite_of_finite (ZMod (p a))
  let _ : ∀ a, IsMulCommutative (S a) := fun a => commutative (b a)
  let c := fun a => GI.FiniteAlgebra.Nonunit.basis (b a)
  let φ := fun a => (S a).val
  let next := fun a => fieldBranch (φ a) (b a) (c a) (full_iff (b a)) (terminal_center (b a))
  have hw := inspect (A := fun a => ↥(S a)) (B := B) (p := p) (n := n)
    (e := fun a => degree (b a)) φ b c h h.terminal_basis h.terminal_images
    (fun _ _ _ => Subtype.ext) next
    (fun f hd => field_word (A := fun z => ↥(S (f z))) (B := fun z => B (f z))
      (p := fun z => p (f z)) (n := fun z => n (f z)) (e := fun z => degree (b (f z)))
      (fun z => φ (f z)) (fun z => b (f z)) (fun z => c (f z)) tw
      (h.reindex f) (h.terminal_basis.reindex f) (h.terminal_images.reindex f)
      (fun z => full_iff (b (f z))) (fun z => terminal_center (b (f z))) hd)
  exact hw.congr fun a => by rw [run_eq]

end GI.RAM.Quartic.Nonunit
