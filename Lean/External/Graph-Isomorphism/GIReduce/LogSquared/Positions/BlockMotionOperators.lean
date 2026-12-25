module

public import GIReduce.LogSquared.Positions.BlockMotionLaw
public import GIReduce.LogSquared.Positions.BlockOperatorCover

@[expose] public section

/-!
# Products of normalizing lifts act modulo one inner automorphism
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Operators MulOpposite

theorem compare {P : Type} [Ring P] (g h z u : Pˣ)
    (he : g.val*h.val = z.val*u.val) (x : P) :
    (↑h⁻¹ : P)*((↑g⁻¹ : P)*x*g.val)*h.val =
    (↑u⁻¹ : P)*((↑z⁻¹ : P)*x*z.val)*u.val := by
  have raw (a b : Pˣ) :
      (↑b⁻¹ : P)*((↑a⁻¹ : P)*x*a.val)*b.val = (↑(a*b)⁻¹ : P)*x*(a*b).val := by
    simp only [mul_inv_rev,Units.val_mul,mul_assoc]
  rw [raw,raw,show g*h = z*u from Units.ext he]

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    {B : Subalgebra F (RowEnd F V)} (D : System B G) [Finite V]
    (k : Type) [Field k] [Algebra k F] [Module k V] [IsScalarTower k F V]

theorem of_system (N : Subgroup G) (H : ∀ g ∈ N, ∃ u : Bˣ, ∀ x : B,
    (↑(D.lift g)⁻¹ : RowEnd F V) * x.val * (D.lift g).val =
      ((↑u⁻¹ : B)*x*u.val).val) :
    Law (cover D k).twist N := by
  constructor
  · intro g h
    obtain ⟨u,hu⟩ := D.defect g h
    refine ⟨opUnit B u,fun x => ?_⟩
    apply unop_injective
    apply Subtype.ext
    have he := compare (D.lift g) (D.lift h) (D.lift (g*h))
      (Units.map B.val.toMonoidHom u) hu x.unop.val
    rw [mul_assoc] at he
    exact he
  · intro g hg
    obtain ⟨u,hu⟩ := H g hg
    refine ⟨opUnit B u,fun x => ?_⟩
    apply unop_injective
    apply Subtype.ext
    have hi := hu x.unop
    rw [mul_assoc (↑u⁻¹ : B)] at hi
    exact hi

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

