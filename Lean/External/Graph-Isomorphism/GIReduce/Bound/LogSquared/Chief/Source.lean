module

public import GIReduce.Bound.Inflation.Job
public import GIReduce.Bound.Ordinary.Elementary.Origin

@[expose] public section

/-!
# The permutation source of an elementary discrepancy

Take the inverse image of the kernel inside the original cover.
Lift each value of the left component map separately. No section
of the quotient homomorphism is required.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer GI.Vector.Source GI.FiniteAlgebra
open scoped IsMulCommutative

variable {G H D : Type} [Group G] [Group H] [Group D]
    (q : H →* G) (hq : Function.Surjective q) (M : Subgroup G)
    [M.Normal] [IsMulCommutative M] (σ : D →* G)
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive M)]

def value (x : M.comap q) : Additive M :=
  Additive.ofMul ⟨q x.val,x.property⟩

theorem realizes (g : D) (y : H) (hy : q y = σ g) :
    Realizes H (conjugate M σ p) (M.comap q) (value q M) y g := by
  intro x
  have hm : y⁻¹ * x.val * y ∈ M.comap q := by
    have hn := (inferInstance : (M.comap q).Normal).conj_mem x.val x.property y⁻¹
    rwa [inv_inv] at hn
  refine ⟨⟨_,hm⟩,rfl, Additive.toMul.injective (Subtype.ext ?_)⟩
  change q (y⁻¹ * x.val * y) =
    (MulAut.conjNormal ((σ g)⁻¹) ((value q M x).toMul)).val
  rw [map_mul,map_mul,map_inv,hy,MulAut.conjNormal_apply,inv_inv]
  rfl

def origin : Origin H (conjugate M σ p) where
  A := M.comap q
  project := value q M
  mul x y := Additive.toMul.injective (Subtype.ext (map_mul q x.val y.val))
  onto x := by
    obtain ⟨y,hy⟩ := hq x.toMul.val
    exact ⟨⟨y,show q y ∈ M from hy.symm ▸ x.toMul.property⟩,
      Additive.toMul.injective (Subtype.ext hy)⟩
  lift g := by
    obtain ⟨y,hy⟩ := hq (σ g)
    exact ⟨y,realizes q M σ p g y hy,realizes q M σ p _ _ (by rw [map_inv,hy,map_inv])⟩

end GI.LogSquared.Chief
