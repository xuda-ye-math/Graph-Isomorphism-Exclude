module

public import GIMachine.Quartic.Affine.Twisted.Power
public import GIMachine.Quartic.Affine.Twisted.Equations
public import GIMachine.Quartic.Affine.Norm.Interface
public import GIMachine.Quartic.Affine.Nonunit.Embedding
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Computing the singular element from a unit twist

The exponent is a quotient of two unary degrees. The scalar is read by
solving a linear system with the original embedding columns. Only the
norm preimage uses the top field and its fixed subfield jointly.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Twisted

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L B : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    [∀ a, Finite (L a)] [∀ a, Nontrivial (B a)] [∀ a, DecidableEq (L a)]
    (φ : ∀ a, L a →ₐ[ZMod (p a)] B a)
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a)}
    {c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (h : Visible Γ b) (g : Visible Γ c)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))))
include h g ht

set_option maxHeartbeats 600000 in
theorem normalize_of (ν : NormPreimage)
    (hm : ∀ a, GI.FiniteAlgebra.Nonunit.Maximal (φ a))
    (i : α → ℕ) (y : ∀ a, B a) (hi : Num Γ i)
    (hw : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (y a)))
    (hu : ∀ a, i a < e a)
    (hf : ∀ a, GI.FiniteAlgebra.Nonunit.First (φ a) (i a) (y a))
    (hy : ∀ a, IsUnit (y a)) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests
      (GI.FiniteAlgebra.Nonunit.normalize (φ a) (Coordinates.fromBasis (b a))
        (c a) (hm a) (i a) (y a) (hu a) (hf a) (hy a)).val) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let r := fun a => Coordinates.fromBasis (c a)
  let T := fun a => (φ a).toLinearMap
  let m := fun a => e a / i a
  let K := fun a => ↥(fixedField (ZMod (p a)) (L a) (i a))
  have deg : Num Γ m := First.Atom.Prime.divide g.size hi
  choose v hv eq using fun a =>
    norm_input (φ a) (d a) (c a) (hm a) (i a) (y a) (hu a) (hf a) (hy a)
  let s := fun a => (r a).solve (d a) (T a) (y a ^ (m a))
  have hs := Elimination.solve r d T (fun a => y a ^ (m a))
    h.prime g.width h.width g.basis ht (h.power y hw deg)
  have he := default_zero (fun a => (r a).tests) s g.width hs
  have hv' : Word Γ (fun a => row (r a).tests (includeUnits (K a) (L a) (v a) : L a)) :=
    (g.inverse (fun a => (s a).getD 0) he).congr fun a =>
      congrArg (row (r a).tests) (hv a).symm
  let t := fun a => (normPreimage (p a) (c a) (m a) (p a ^ i a - 1)
    (p a ^ e a - 1) (v a) : L a)
  have ht' : Word Γ (fun a => row (r a).tests (t a)) :=
    ν (K := K) (L := L) g v hv' deg hi
  have hφ := push T d c h.prime h.width g.size ht t ht'
  have hp := h.mul (fun a => φ a (t a)) y hφ hw
  exact (sub_row h.prime hp h.one).congr fun a => congrArg (row (d a).tests) (eq a)

end GI.RAM.Quartic.Nonunit.Twisted
