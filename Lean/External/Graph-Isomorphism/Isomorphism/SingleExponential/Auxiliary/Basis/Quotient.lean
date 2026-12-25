module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Transport

@[expose] public section

/-!
# Multiplication through a displayed algebra quotient

Lift both inputs by elimination, multiply the chosen representatives
and apply the algebra map. No multiplicative section is required.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

namespace Map

variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]

section

variable {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)}
    {T : ∀ i, V i →ₗ[ZMod (p i)] W i} (h : Map Γ b c T)
include h

theorem solve (x : ∀ i, W i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Word Γ (fun i => Elimination.result (axes (b i)).tests
      ((axes (b i)).solve (axes (c i)) (T i) (x i))) :=
  Elimination.solve (fun i => axes (b i)) (fun i => axes (c i)) T x
    h.source.prime h.source.width h.target.width h.source.basis h.images hx

theorem preimage (x : ∀ i, W i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Word Γ (fun i => vector (b i)
      (((axes (b i)).solve (axes (c i)) (T i) (x i)).getD 0)) :=
  Nonunit.default_zero (fun i => (axes (b i)).tests) _ h.source.width (h.solve x hx)

end

variable {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {B : α → Type} [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}
    (f : ∀ i, A i →ₐ[ZMod (p i)] B i) (s : ∀ i, Function.Surjective (f i))
    (h : Map Γ a b (fun i => (f i).toLinearMap)) (d : Nonunit.Visible Γ a)

include s h d

theorem quotient : Nonunit.Visible Γ b := by
  refine ⟨h.target.prime,h.target.size,?_,?_⟩
  · exact (h.apply (fun _ => 1) d.one).congr fun i =>
      congrArg (vector (b i)) (map_one (f i))
  intro β Δ e k x y hx hy
  let u := h.weaken k
  have hx' := u.preimage x hx
  have hy' := u.preimage y hy
  apply (u.apply _ ((d.weaken k).mul _ _ hx' hy')).congr
  intro z
  apply congrArg (vector (b (e z)))
  rw [AlgHom.toLinearMap_apply,map_mul]
  exact congrArg₂ (· * ·)
    ((axes (a (e z))).solve_getD (axes (b (e z))) (f (e z)).toLinearMap (x z) (s (e z) _))
    ((axes (a (e z))).solve_getD (axes (b (e z))) (f (e z)).toLinearMap (y z) (s (e z) _))

end Map

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
