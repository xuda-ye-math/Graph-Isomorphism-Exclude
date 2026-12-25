module

public import GITheory.Abelian.Preliminary.Moves
public import GITheory.Abelian.Preliminary.Aggregate.Choice

@[expose] public section

/-!
# Transport through containing images

When an accepted subgroup of a containing image lies inside the
block kernel, its transport follows from the containing groups.
No transitivity or irreducibility of the block kernels is needed.
-/

namespace GI.Abelian.Preliminary.Aggregate

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {J : I → Type} [∀ i, Group (J i)]
    (π : G →* Q) {R : ∀ i, Subgroup (J i)} (e : π.ker ≃* (∀ i, ↥(R i)))

def Transports : Prop := ∀ (g : G) (i : I), ∃ j, ∃ α : J j ≃* J i,
    ∀ x : π.ker, (e (MulAut.conjNormal g x) i).val = α (e x j).val

variable {π e} [∀ i, Finite (J i)] {E : ∀ i, Subgroup (J i)} [∀ i, (E i).Normal]

theorem Transports.accepted (m : Transports π e) (h : ∀ i, Heavy.Accept (E i)) :
    (product π e (fun i => (E i).subgroupOf (R i))).Normal := by
  constructor
  intro y hy g
  obtain ⟨x,rfl,hx⟩ := (product_mem π e _).mp hy
  refine (product_mem π e _).mpr ⟨MulAut.conjNormal g x,MulAut.conjNormal_apply g x,?_⟩
  intro i
  obtain ⟨j,α,hα⟩ := m g i
  change (e (MulAut.conjNormal g x) i).val ∈ E i
  rw [hα,← (h j).transport (h i) α]
  exact mem_map_of_mem _ (hx j)

theorem Transports.centers (m : Transports π e) (h : ∀ i, Heavy.Accept (E i)) :
    (product π e (Direct.centers (fun i => (E i).subgroupOf (R i)))).Normal :=
  normal_centers (m.accepted h)

end GI.Abelian.Preliminary.Aggregate
