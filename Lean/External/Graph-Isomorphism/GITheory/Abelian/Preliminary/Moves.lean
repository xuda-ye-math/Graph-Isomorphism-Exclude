module

public import GITheory.Abelian.Preliminary.Product

@[expose] public section

/-!
# Transport of coordinates in the ambient group

The image coordinate is a specified isomorphism applied to one input
coordinate. The hypothesis does not require the restricted top to act
transitively. The characteristic selection yields a normal subgroup of
the ambient group and a normal product of centers.
-/

namespace GI.Abelian.Preliminary

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i))

def Moves : Prop := ∀ (g : G) (i : I), ∃ j, ∃ α : K j ≃* K i,
    ∀ x : π.ker, e (MulAut.conjNormal g x) i = α (e x j)

variable {π e} {E : ∀ i, Subgroup (K i)}

theorem Moves.normal (m : Moves π e)
    (h : ∀ i j (α : K j ≃* K i), (E j).map α.toMonoidHom = E i) :
    (product π e E).Normal := by
  constructor
  intro y hy g
  obtain ⟨x,rfl,hx⟩ := (product_mem π e E).mp hy
  refine (product_mem π e E).mpr ⟨MulAut.conjNormal g x,MulAut.conjNormal_apply g x,?_⟩
  intro i
  obtain ⟨j,α,hα⟩ := m g i
  rw [hα,← h i j α]
  exact mem_map_of_mem _ (hx j)

theorem normal_centers (hn : (product π e E).Normal) :
    (product π e (Direct.centers E)).Normal := by
  rw [← center_product]
  infer_instance

variable [∀ i, (E i).Normal] [∀ i, Finite (K i)]

theorem Moves.accepted (m : Moves π e) (h : ∀ i, Heavy.Accept (E i)) :
    (product π e E).Normal :=
  m.normal (fun i j α => (h j).transport (h i) α)

theorem Moves.centers (m : Moves π e) (h : ∀ i, Heavy.Accept (E i)) :
    (product π e (Direct.centers E)).Normal :=
  normal_centers (m.accepted h)

theorem Moves.transport (m : Moves π e) (h : ∀ i, Heavy.Accept (E i)) (g : G) (i : I) :
    ∃ j, ∀ x : π.ker,
      e (MulAut.conjNormal g x) i ∈ centralizer (E i : Set (K i)) ↔
        e x j ∈ centralizer (E j : Set (K j)) := by
  obtain ⟨j,α,hα⟩ := m g i
  refine ⟨j,fun x => ?_⟩
  rw [hα,← Direct.transport (h j) (h i) α]
  exact mem_map_iff_mem α.injective

end GI.Abelian.Preliminary
