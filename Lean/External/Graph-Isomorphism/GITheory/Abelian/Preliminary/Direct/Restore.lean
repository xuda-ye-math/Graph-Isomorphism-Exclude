module

public import GITheory.Abelian.Preliminary.Direct.Diagonal
public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Recombining action matching with the residual quotient

The linked test allows a different witness in the source on each
action class. The quotient test allows one global witness up to the
accepted subgroups. Together they are exactly membership up to the
product of the centers. This formulation keeps the original ambient
group, so it also applies before a permutation chart is chosen.
-/

namespace GI.Abelian.Preliminary.Direct

open Subgroup Function

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)

abbrev source := A.comap π.ker.subtype

def coordinate (i : I) : source π A →* K i :=
  (Pi.evalMonoidHom K i).comp (e.toMonoidHom.comp (source π A).subtype)

theorem coordinate_onto (h : Covers π e A) (i : I) :
    Surjective (coordinate π e A i) := by
  intro y
  obtain ⟨x,hx,he⟩ := h i y
  exact ⟨⟨x,hx⟩,he⟩

def saturated (U : ∀ i, Subgroup (K i)) : Set G :=
  {g | ∃ x : π.ker, x.val⁻¹ * g ∈ A ∧ ∀ i, e x i ∈ U i}

theorem subset_saturated (U : ∀ i, Subgroup (K i)) :
    (A : Set G) ⊆ saturated π e A U := by
  intro g hg
  exact ⟨1,by simpa using hg,fun i => by rw [map_one,Pi.one_apply]; exact one_mem _⟩

variable (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]

def centers (i : I) := (center (E i)).map (E i).subtype

def expanded : Set G :=
  {g | ∃ x : π.ker, x.val⁻¹ * g ∈ A ∧ Linked E (coordinate π e A) (e x)}

theorem change_anchor {g : G} (h : g ∈ expanded π e A E)
    (y : π.ker) (hy : y.val⁻¹ * g ∈ A) :
    Linked E (coordinate π e A) (e y) := by
  obtain ⟨x,hx,hl⟩ := h
  have hxy : x⁻¹*y ∈ source π A := by
    change x.val⁻¹ * y.val ∈ A
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      A.mul_mem hx (A.inv_mem hy)
  have t := linked_mul E (coordinate π e A) hl ⟨_,hxy⟩
  change Linked E (coordinate π e A) (e x * e (x⁻¹*y)) at t
  rwa [← map_mul,mul_inv_cancel_left] at t

theorem central_subset :
    saturated π e A (centers E) ⊆ expanded π e A E ∩ saturated π e A E := by
  rintro g ⟨x,hx,hz⟩
  refine ⟨⟨x,hx,?_⟩,⟨x,hx,fun i => map_subtype_le _ (hz i)⟩⟩
  intro i
  refine ⟨1,fun j _ => ?_⟩
  rw [map_one,eq_comm,central_iff]
  obtain ⟨z,cz,he⟩ := hz j
  rw [← he]
  exact mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val (mem_center_iff.mp cz ⟨y,hy⟩)

variable [Finite I] [∀ i, Finite (K i)]

theorem restore (ha : Covers π e A) (h : ∀ i, Heavy.Accept (E i))
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    expanded π e A E ∩ saturated π e A E = saturated π e A (centers E) := by
  refine Set.Subset.antisymm ?_ (central_subset π e A E)
  rintro g ⟨hl,y,hy,hE⟩
  obtain ⟨d,hd⟩ := lift_center E (coordinate π e A) h (coordinate_onto π e A ha) equiv hE
    (change_anchor π e A E hl y hy)
  refine ⟨y * d.val⁻¹,?_,fun j => ?_⟩
  · change (y.val * d.val.val⁻¹)⁻¹ * g ∈ A
    rw [mul_inv_rev,inv_inv,mul_assoc]
    exact A.mul_mem d.property hy
  · rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply]
    exact hd j

theorem surviving (ha : Covers π e A) (h : ∀ i, Heavy.Accept (E i))
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (T : Set G) :
    (T ∩ expanded π e A E) ∩ saturated π e A E =
      T ∩ saturated π e A (centers E) := by
  rw [Set.inter_assoc,restore π e A E ha h equiv]

end GI.Abelian.Preliminary.Direct
