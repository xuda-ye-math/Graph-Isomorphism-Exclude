module

public import GITheory.LogSquared.Positions.MoveRotate

@[expose] public section

/-!
# One choice of conjugate perfect lifts independent of the module
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Blocks
variable {Q I : Type} [Group Q] {D S : I → Type} [∀ i, Group (D i)] [∀ i, Group (S i)]
    (A : Blocks Q D S) [Fintype I]
variable {G : Type} [Group G] (π : G →* Q)

variable {J : Type} (r : J ↪ I) (f : I → J)

def Short (H : Subgroup G) (b : ℕ) : Prop :=
  ∃ s : List G, listGroup s = H ∧ s.length ≤ b

theorem Short.map {H : Subgroup G} {b : ℕ} (h : Short H b) (u : G →* Q) :
    Short (H.map u) b := by
  obtain ⟨s,hs,hl⟩ := h
  exact ⟨s.map u,by rw [listGroup_map,hs],by simpa using hl⟩

theorem transfer (H : Subgroup G) (g u : G) :
    H.map (MulAut.conj g).toMonoidHom =
      (H.map (MulAut.conj u).toMonoidHom).map (MulAut.conj (g*u⁻¹)).toMonoidHom := by
  rw [map_map]
  congr 1
  ext x
  change g*x*g⁻¹ = (g*u⁻¹)*(u*x*u⁻¹)*(g*u⁻¹)⁻¹
  group

variable [Finite G] [∀ i, Group.IsPerfect (D i)] {b : ℕ}
    (hp : Surjective π) (hr : LeftInverse f r) (ht : A.Transitive f)
    (hs : ∀ j, Short (⊤ : Subgroup (D (r j))) b)
include hp hs

omit [Fintype I] in
theorem choose_first (j : J) : ∃ H : Subgroup G, Group.IsPerfect H ∧
    H.map π = (A.put (r j)).range ∧ Short H b := by
  obtain ⟨L⟩ := RadicalFree.exists_lift π hp _ (A.faithful (r j))
  obtain ⟨s,hg,hl⟩ := hs j
  obtain ⟨l,h₁,h₂⟩ := lift_length L s hg
  refine ⟨L.L,inferInstance,?_,l,h₁,h₂.le.trans hl⟩
  rw [← subtype_range L.L,← MonoidHom.range_comp]
  have he : π.comp L.L.subtype = (A.put (r j)).comp L.proj := MonoidHom.ext L.agrees
  rw [he,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr L.onto,Subgroup.map_top]

include hr ht in
theorem choose_all :
    ∃ B : I → Subgroup G, (∀ i, Group.IsPerfect (B i)) ∧
      (∀ i, (B i).map π = (A.put i).range) ∧ (∀ i, Short (B i) b) ∧
      ∀ j, ∀ i ∈ siblings f (r j), ∃ g : G, B i = (B (r j)).map (MulAut.conj g).toMonoidHom := by
  choose H hH he hl using A.choose_first π r hp hs
  choose g hg using fun i => A.move_to π f hp ht (i := r (f i)) (k := i)
    (hr (f i)).symm (H (f i)) (he (f i))
  refine ⟨fun i => (H (f i)).map (MulAut.conj (g i)).toMonoidHom,?_,hg,?_,?_⟩
  · intro i
    have := hH (f i)
    exact Group.IsPerfect.map _
  · exact fun i => (hl (f i)).map _
  intro j i hi
  dsimp only
  rw [(member f _ _).mp hi]
  exact ⟨_,transfer _ _ _⟩

end Blocks
end Movement

end GI.LogSquared.Positions
end

