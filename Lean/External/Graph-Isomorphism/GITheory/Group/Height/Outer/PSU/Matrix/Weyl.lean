module

public import GITheory.Group.Height.Outer.PSU.Basic
public import GITheory.Group.Height.Outer.PSU.Matrix.Plane

@[expose] public section

/-!
# The exchange and split torus on the hyperbolic pair

A skew scalar compensates for the sign in the determinant-one exchange.
A fixed scalar gives the diagonal isometry.
-/

namespace GI.Height.OuterBudget.Unitary

variable (ι : Type*) {F : Type*} [Field F] [StarRing F] [Fintype ι]

def weyl (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ) : SU ι F :=
  ⟨Plane.exchange (ι → F) δ,(mem_SU _).mpr ⟨by
    intro v w
    rw [Plane.exchange_apply _ δ hd,Plane.exchange_apply _ δ hd]
    simp only [form,star_mul,star_neg,star_inv₀,hs,← neg_inv]
    field_simp
    ring,Plane.exchange_det _ _⟩⟩

theorem weyl_apply (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ) (v : V ι F) :
    (weyl ι δ hd hs).val v = (δ⁻¹*v.2.2,v.2.1,-δ*v.1) :=
  Plane.exchange_apply _ _ hd _

def torus (t : F) (ht : t ≠ 0) (hs : star t = t) : SU ι F :=
  ⟨Plane.diagonal (ι → F) t,(mem_SU _).mpr ⟨by
    intro v w
    rw [Plane.diagonal_apply _ t ht,Plane.diagonal_apply _ t ht]
    simp only [form,star_mul,star_inv₀,hs]
    field_simp,Plane.diagonal_det _ _⟩⟩

theorem torus_apply (t : F) (ht : t ≠ 0) (hs : star t = t) (v : V ι F) :
    (torus ι t ht hs).val v = (t⁻¹*v.1,v.2.1,t*v.2.2) :=
  Plane.diagonal_apply _ _ ht _

end GI.Height.OuterBudget.Unitary
