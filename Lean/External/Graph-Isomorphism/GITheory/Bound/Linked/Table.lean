module

public import GITheory.Table.Closure

@[expose] public section

/-!
# Partial matching on a family of fibers

A subgroup acts on points and a homomorphism controls the row
permutation. Only points in the listed fibers are constrained.
This permits intermediate stages with some rows still unvisited.
-/

namespace GI.Faithful.Linked

structure System (G Q I X : Type*) [Group G] [Group Q] where
  top : G →* Q
  rows : RightAction Q I
  points : RightAction G X
  fiber : I → Set X
  moves : ∀ g i x, x ∈ fiber i → points.act x g ∈ fiber (rows.act i (top g))

namespace System

variable {G Q I X C : Type*} [Group G] [Group Q] (S : System G Q I X)
    (a b : X → C)

def holds (i : I) (g : G) : Prop := ∀ x ∈ S.fiber i, a x = b (S.points.act x g)

def entry (i j : I) : Set G :=
  {g | S.rows.act i (S.top g) = j ∧ S.holds a b i g}

def matrix : Table Q I := fun i j => S.top '' S.entry a b i j

def solutions : Set G := {g | ∀ i, S.holds a b i g}

theorem back {g : G} {i j : I} (hg : S.rows.act i (S.top g) = j)
    {x : X} (hx : x ∈ S.fiber j) : S.points.act x g⁻¹ ∈ S.fiber i := by
  simpa only [map_inv,← hg,S.rows.act_inv] using S.moves g⁻¹ j x hx

theorem rectangle : Rectangle (S.entry a b) := by
  rintro i i' j j' g h k ⟨hg,ag⟩ ⟨hh,ah⟩ ⟨hk,ak⟩
  refine ⟨?_,?_⟩
  · rw [map_mul,map_mul,map_inv]
    exact S.rows.act_ternary hg hh hk
  intro x hx
  have hy := S.back hh (hg ▸ S.moves g i x hx)
  rw [S.points.act_mul,S.points.act_mul,ag x hx,← ak _ hy,ah _ hy,S.points.inv_act]

theorem compatible : Compatible S.rows (S.matrix a b) where
  moves := by
    rintro i j q ⟨g,hg,rfl⟩
    exact hg.1
  ternary := by
    rintro i i' j j' _ _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨_,S.rectangle a b hg hh hk,by rw [map_mul,map_mul,map_inv]⟩

theorem top_solution {g : G} (hg : g ∈ S.solutions a b) :
    S.top g ∈ Matches S.rows (S.matrix a b) :=
  fun i => ⟨g,⟨rfl,hg i⟩,rfl⟩

theorem relocate {g : G} {i j : I} (hg : S.rows.act i (S.top g) = j)
    {x : X} (hx : x ∈ S.fiber i) : S.points.act x g ∈ S.fiber j := by
  exact hg ▸ S.moves g i x hx

theorem solutions_ternary : TernaryClosed (S.solutions a b) := by
  intro g h k hg hh hk i
  let i' := S.rows.act (S.rows.act i (S.top g)) (S.top h)⁻¹
  have hg' : g ∈ S.entry a b i (S.rows.act i (S.top g)) := ⟨rfl,hg i⟩
  have hh' : h ∈ S.entry a b i' (S.rows.act i (S.top g)) := ⟨S.rows.inv_act _ _, hh i'⟩
  have hk' : k ∈ S.entry a b i' (S.rows.act i' (S.top k)) := ⟨rfl,hk i'⟩
  exact (S.rectangle a b hg' hh' hk').2

end System
end GI.Faithful.Linked
