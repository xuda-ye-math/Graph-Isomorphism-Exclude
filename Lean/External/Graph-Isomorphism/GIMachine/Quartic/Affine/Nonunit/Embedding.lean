module

public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-!
# Embeddings of prime-field vector spaces

A table of images on the source basis suffices to convert coordinates in
both directions along an injection. In particular a subalgebra inherits
multiplication in the chosen subalgebra basis.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]

section Linear

variable {V W : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    [∀ a, AddCommGroup (W a)] [∀ a, Module (ZMod (p a)) (W a)]
    (T : ∀ a, V a →ₗ[ZMod (p a)] W a) (d : ∀ a, Coordinates (ZMod (p a)) (W a))
    (c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (V a))
    (hp : Num Γ p) (hd : Num Γ (fun a => (d a).tests.length)) (he : Num Γ e)
    (ht : Word Γ (fun a => rows (d a).tests ((Coordinates.fromBasis (c a)).gens.map (T a))))
include hp hd he ht

theorem push (x : ∀ a, V a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests (x a))) :
    Word Γ (fun a => row (d a).tests (T a (x a))) :=
  Operators.eval (fun a => Coordinates.fromBasis (c a)) (fun a => (d a).tests) T x
    hp (basis_width c he) hd (basis_rows c hp he) ht hx

theorem pull (hi : ∀ a, Function.Injective (T a)) (x : ∀ a, V a)
    (hx : Word Γ (fun a => row (d a).tests (T a (x a)))) :
    Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests (x a)) := by
  let f := fun a => Coordinates.fromBasis (c a)
  have hc := basis_width c he
  have hs := solve f d T (fun a => T a (x a)) hp hc hd (basis_rows c hp he) ht hx
  apply (default_zero (fun a => (f a).tests) _ hc hs).congr
  intro a
  apply congrArg (row (f a).tests)
  exact hi a ((f a).solve_getD (d a) (T a) (T a (x a)) ⟨x a,rfl⟩)

end Linear

namespace Visible

variable {A B : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a)}
    (h : Visible Γ b) (φ : ∀ a, A a →ₐ[ZMod (p a)] B a)
    (c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (A a))
include h

theorem restrict (hi : ∀ a, Function.Injective (φ a)) (he : Num Γ e)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a)))) : Visible Γ c := by
  let T := fun a => (φ a).toLinearMap
  let d := fun a => Coordinates.fromBasis (b a)
  refine ⟨h.prime,he,?_,?_⟩
  · exact pull T d c h.prime h.width he ht hi (fun _ => 1)
      (h.one.congr fun a => congrArg (row (d a).tests) (map_one (φ a)).symm)
  · intro β Δ f inc x y hx hy
    let T' := fun z => T (f z)
    let d' := fun z => d (f z)
    let c' := fun z => c (f z)
    have h' := h.weaken inc
    have ev := push T' d' c' h'.prime h'.width (he.weaken inc) (ht.weaken inc)
    have hxy := h'.mul (fun z => T' z (x z)) (fun z => T' z (y z)) (ev x hx) (ev y hy)
    exact pull T' d' c' h'.prime h'.width (he.weaken inc) (ht.weaken inc)
      (fun z => hi (f z)) (fun z => x z * y z)
      (hxy.congr fun z => congrArg (row (d' z).tests) (map_mul (φ (f z)) _ _).symm)

end Visible
end GI.RAM.Quartic.Nonunit
