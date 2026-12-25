module

public import GITheory.Bound.Cyclic.Affine
public import GITheory.Vector.Affine.Digit.Powers

@[expose] public section

/-!
# A single prime step inside the cyclic kernel

When the comparison modulo A^m has succeeded, the comparison modulo
A^(m*p) acts on the image of A^m. Its order divides p. Large primes
therefore contribute just a singleton, even on a very large cover.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful

variable {d : ℕ} (J : TopBase d) (m p : ℕ)

def layer := (Powers.group J.subgroup m).map (J.transition (m*p))

instance normal : (layer J m p).Normal :=
  Subgroup.Normal.map inferInstance _ (J.onto _)

instance cyclic : IsCyclic (layer J m p) := by
  have h : layer J m p ≤ J.visible (m*p) := Subgroup.map_mono (Powers.le J.subgroup m)
  exact isCyclic_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

theorem killed (x : layer J m p) : x^p = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one]
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := x.property
  rw [← he,← map_pow,← MonoidHom.mem_ker,J.transition_ker]
  exact ⟨y,hy,pow_mul y m p⟩

theorem divides : Nat.card (layer J m p) ∣ p := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := layer J m p)
  rw [← hx]
  exact orderOf_dvd_of_pow_eq_one (killed J m p x)

theorem order (hp : p.Prime) : Nat.card (layer J m p) ≤ max 1 d := by
  rcases (Nat.dvd_prime hp).mp (divides J m p) with h|h
  · exact h.le.trans (le_max_left _ _)
  have hc : GammaHat d (layer J m p) := (J.level (m*p)).classBound.subgroup _
  rw [h]
  exact (GI.Vector.Affine.Digit.prime_le hc hp h.symm.dvd).trans (le_max_right _ _)

theorem difference {x y : J.cover.group}
    (h : (J.powerCover m).project x = (J.powerCover m).project y) :
    (J.powerCover (m*p)).project x * ((J.powerCover (m*p)).project y)⁻¹ ∈ layer J m p := by
  have ha := ((J.powerCover m).project_eq_iff x y).mp h
  refine ⟨J.cover.project (x*y⁻¹),ha,?_⟩
  change J.transition (m*p) (J.cover.project (x*y⁻¹)) =
    J.transition (m*p) (J.cover.project x) * (J.transition (m*p) (J.cover.project y))⁻¹
  rw [map_mul,map_inv,map_mul,map_inv]

end GI.LogSquared.Cyclic
