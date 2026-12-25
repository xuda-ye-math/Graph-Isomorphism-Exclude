module

public import GITheory.Auxiliary.Residue.Family
public import GITheory.Auxiliary.Common.Kernel

@[expose] public section

/-!
# Unit lifting and congruences

An allowed unit in any image can be lifted at the specified label.
Surjectivity is required only for the map onto the image of the
coefficient algebra, even if the ambient map is not onto.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open GI.Auxiliary.Projection

namespace Family

variable (E : Family F G M)

variable (B : Family F H M)
variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)

def coeffMap : E.coeff →ₐ[F] E.coeff.map π :=
  (π.comp E.coeff.val).codRestrict _ (fun a => ⟨a.val,a.property,rfl⟩)

theorem onto : Function.Surjective (E.coeffMap π) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem liftable [Finite M] [Finite W] {g : G} {v : Wˣ} (hv : (E.map π).allows g v) :
    ∃ u, E.allows g u ∧ Units.map π.toMonoidHom u = v := by
  obtain ⟨b,hb,rfl⟩ := ((E.map π).iff_unit g v).mp hv
  obtain ⟨a,ha⟩ := units_surjective F (E.coeffMap π).toRingHom (E.onto π)
    (restrictUnit (E.coeff.map π) b hb)
  let w := Units.map E.coeff.val.toMonoidHom a
  have he : Units.map π.toMonoidHom w = b := Units.ext (congrArg Subtype.val ha)
  exact ⟨w * E.lift g,E.correct a.val.property g,by rw [map_mul,he]; rfl⟩

def equation (u : Mˣ) (x : G × H) := ∃ z, E.allows x.1 z ∧ B.allows x.2 (z*u⁻¹)

def congruent (u : Mˣ) (x : G × H) := ∃ p v, E.allows x.1 p ∧ B.allows x.2 v ∧
  π p.val = π (v*u).val

variable {u : Mˣ} {x : G × H}

theorem necessary (h : E.equation B u x) : E.congruent B π u x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,_,hz,he,by rw [inv_mul_cancel_right]⟩

theorem image [Finite M] [Finite W] :
    E.congruent B π u x ↔ (E.map π).equation (B.map π) (Units.map π.toMonoidHom u) x := by
  let f := Units.map π.toMonoidHom
  constructor
  · rintro ⟨p,v,hp,hv,h⟩
    have e : f p = f (v*u) := Units.ext h
    refine ⟨f p,E.preserves π hp,?_⟩
    rw [e,map_mul,mul_inv_cancel_right]
    exact B.preserves π hv
  · rintro ⟨z,hp,hv⟩
    obtain ⟨p,hp',e⟩ := E.liftable π hp
    obtain ⟨v,hv',e'⟩ := B.liftable π hv
    refine ⟨p,v,hp',hv',?_⟩
    have hh : f p = f (v*u) := by rw [map_mul,e,e',inv_mul_cancel_right]
    exact congrArg Units.val hh

end Family

end GI.Auxiliary.Residue
