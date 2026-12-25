module

public import GITheory.Abelian.Types.SynchronizedSource

@[expose] public section

/-!
# Intersecting before the linear quotient

A representation of the synchronized group suffices if its kernel acts
trivially on the vector space. Intersect the simultaneous image with
the image of the entire synchronized transporter, then pull back.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V] [Fintype (Index ρ H)] {B : Type*} [Group B]
    (φ : p.synchronized ρ →* B) (x y : V)

def first : G →* B := φ.comp (p.together ρ)

def second := φ '' {z | (p.vectors ρ).act x z = y}

def agreement := (↑(p.first ρ φ).range : Set B) ∩ p.second ρ φ x y

variable (hφ : φ.ker ≤ (p.denote ρ).ker)

include hφ in
theorem same_vector {z w : p.synchronized ρ} (he : φ z = φ w) :
    (p.vectors ρ).act x z = (p.vectors ρ).act x w := by
  have h : z * w⁻¹ ∈ φ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hd := MonoidHom.mem_ker.mp (hφ h)
  rw [map_mul,map_inv,mul_inv_eq_one] at hd
  rw [vectors,RightAction.comap_act,RightAction.comap_act,hd]

include hφ in
theorem through : p.first ρ φ ⁻¹' p.second ρ φ x y = {g | ρ.act g x = y} := by
  ext g
  constructor
  · rintro ⟨z,hz,he⟩
    exact (p.simultaneous ρ g x).symm.trans
      ((p.same_vector ρ φ x hφ (show φ (p.together ρ g) = φ z from he.symm)).trans hz)
  · intro hg
    exact ⟨p.together ρ g,(p.simultaneous ρ g x).trans hg,rfl⟩

include hφ in
theorem pull : p.first ρ φ ⁻¹' p.agreement ρ φ x y = {g | ρ.act g x = y} := by
  rw [← p.through ρ φ x y hφ]
  ext g
  exact and_iff_right (show p.first ρ φ g ∈ (p.first ρ φ).range from ⟨g,rfl⟩)

include hφ in
theorem exact_image : p.first ρ φ '' {g | ρ.act g x = y} = p.agreement ρ φ x y := by
  rw [← p.through ρ φ x y hφ]
  ext z
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,rfl⟩,hg⟩
  · rintro ⟨⟨g,rfl⟩,hg⟩
    exact ⟨g,hg,rfl⟩

end GI.Abelian.Types.Projection
