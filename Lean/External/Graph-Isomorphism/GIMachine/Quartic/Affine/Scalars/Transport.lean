module

public import GIMachine.Quartic.Affine.Nonunit.Visible

@[expose] public section

/-!
# Transport a visible algebra without changing its word format
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

theorem mapped_row {p n : ℕ} [Fact p.Prime] {A B : Type}
    [Ring A] [Algebra (ZMod p) A] [Ring B] [Algebra (ZMod p) B]
    (b : Basis (Fin n) (ZMod p) A) (e : A ≃ₐ[ZMod p] B) (x : B) :
    row (Coordinates.fromBasis (b.map e.toLinearEquiv)).tests x =
      row (Coordinates.fromBasis b).tests (e.symm x) := by
  simp only [row,values,Coordinates.fromBasis,List.map_map,Function.comp_def]
  rfl

theorem Visible.transport {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A B : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b) (f : ∀ a, A a ≃ₐ[ZMod (p a)] B a) :
    Visible Γ (fun a => (b a).map (f a).toLinearEquiv) := by
  refine ⟨h.prime,h.size,h.one.congr (fun a => ?_),?_⟩
  · rw [mapped_row,map_one]
  intro β Δ e inc x y hx hy
  have hxy := h.product inc (fun z => (f (e z)).symm (x z)) (fun z => (f (e z)).symm (y z))
    (hx.congr fun z => mapped_row _ _ _) (hy.congr fun z => mapped_row _ _ _)
  apply hxy.congr
  intro z
  rw [mapped_row,map_mul]

end GI.RAM.Quartic.Nonunit
