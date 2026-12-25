module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCell

@[expose] public section

/-! # Read off positivity of each factor from the actual tensor rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {F X : Type} [Field F] [Fintype X] {W : X → Type}
    [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    {w : X → ℕ} (B : ∀ x, Basis (Fin (w x)) F (W x))
    {m : ℕ} (d : Basis (Fin m) F (⨂[F] x, W x))

include d B
theorem dimensions : m = ∏ x, w x := by
  classical
  have h := (finrank_eq_card_basis d).symm.trans (finrank_eq_card_basis (Basis.piTensorProduct B))
  simpa only [Fintype.card_pi,Fintype.card_fin] using h

theorem positiveWidth (h : m ≠ 0) (x : X) : NeZero (w x) := by
  refine ⟨fun hx => h ((dimensions B d).trans ?_)⟩
  classical
  exact Finset.prod_eq_zero (Finset.mem_univ x) hx

variable [DecidableEq X] [∀ x, NeZero (w x)] {l : List X} (hl : Listing l)

include hl in
theorem columnCount : (indices w l).length = m := by
  rw [indices_length _ _ hl.nodup,hl.univ,dimensions B d]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
