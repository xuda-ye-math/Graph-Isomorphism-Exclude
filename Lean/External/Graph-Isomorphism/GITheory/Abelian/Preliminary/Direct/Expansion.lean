module

public import GITheory.Abelian.Preliminary.Direct.Invariant

@[expose] public section

/-!
# The subgroup used for the first matching operation

The enlarged source is an actual subgroup. Its kernel is precisely
the linked tuples. Both this subgroup and the second source admit
explicit independence statements in the action coordinates.
-/

namespace GI.Abelian.Preliminary.Direct

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]

theorem expanded_iff (g : G) : g ∈ expanded π e A E ↔
    ∃ x ∈ linkedGroup π e A E, ∃ a ∈ A, x.val * a = g := by
  constructor
  · rintro ⟨x,ha,hx⟩
    exact ⟨x,hx,_,ha,mul_inv_cancel_left _ _⟩
  rintro ⟨x,hx,a,ha,rfl⟩
  exact ⟨x,by rwa [inv_mul_cancel_left],hx⟩

theorem expanded_kernel (x : π.ker) :
    x.val ∈ expanded π e A E ↔ x ∈ linkedGroup π e A E := by
  constructor
  · intro hx
    exact change_anchor π e A E hx x (by rw [inv_mul_cancel]; exact one_mem _)
  exact fun hx => ⟨x,by rw [inv_mul_cancel]; exact one_mem _,hx⟩

variable [∀ i, Finite (K i)] (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))

def expansion : Subgroup G where
  carrier := expanded π e A E
  one_mem' := (expanded_kernel π e A E 1).mpr (one_mem _)
  mul_mem' := by
    intro x y hx hy
    obtain ⟨u,hu,a,ha,rfl⟩ := (expanded_iff π e A E x).mp hx
    obtain ⟨v,hv,b,hb,rfl⟩ := (expanded_iff π e A E y).mp hy
    refine (expanded_iff π e A E _).mpr
      ⟨u * MulAut.conjNormal a v,mul_mem hu (linked_conj π e A E m h ha hv),
        a*b,mul_mem ha hb,?_⟩
    rw [Subgroup.coe_mul,MulAut.conjNormal_apply]
    simp only [mul_assoc,inv_mul_cancel_left]
  inv_mem' := by
    intro x hx
    obtain ⟨u,hu,a,ha,rfl⟩ := (expanded_iff π e A E x).mp hx
    refine (expanded_iff π e A E _).mpr
      ⟨MulAut.conjNormal a⁻¹ (u⁻¹),linked_conj π e A E m h (inv_mem ha) (inv_mem hu),
        a⁻¹,inv_mem ha,?_⟩
    rw [MulAut.conjNormal_apply,Subgroup.coe_inv,mul_inv_rev,inv_mul_cancel_right]

theorem le_expansion : A ≤ expansion π e A E m h := by
  intro g hg
  exact (expanded_iff π e A E _).mpr ⟨1,one_mem _,g,hg,one_mul _⟩

theorem expansion_top : (expansion π e A E m h).map π = A.map π := by
  refine le_antisymm ?_ (map_mono (le_expansion π e A E m h))
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨x,hx,a,ha,rfl⟩ := (expanded_iff π e A E g).mp hg
  exact ⟨a,ha,by rw [map_mul,MonoidHom.mem_ker.mp x.property,one_mul]⟩

theorem expansion_kernel :
    source π (expansion π e A E m h) = linkedGroup π e A E :=
  Subgroup.ext (expanded_kernel π e A E)

theorem expansion_independent (x : π.ker)
    (hx : ∀ i, ∃ y : π.ker, y.val ∈ expansion π e A E m h ∧
      ∀ j, blocks E (coordinate π e A) j = blocks E (coordinate π e A) i →
        action (E j) (e y j) = action (E j) (e x j)) :
    x.val ∈ expansion π e A E m h := by
  apply (expanded_kernel π e A E _).mpr
  intro i
  obtain ⟨y,hy,he⟩ := hx i
  obtain ⟨d,hd⟩ := (expanded_kernel π e A E y).mp hy i
  exact ⟨d,fun j hj => (hd j hj).trans (he j hj)⟩

end GI.Abelian.Preliminary.Direct
