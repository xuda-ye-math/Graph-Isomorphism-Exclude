module

public import GITheory.LogSquared.Positions.MoveSupports

@[expose] public section

/-!
# Transport arbitrary lifts by permutations of the original block images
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

def siblings (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun x => f x = f i

theorem member (i x : I) : x ∈ siblings f i ↔ f x = f i := by
  classical
  simp [siblings]

theorem same (i x : I) (h : x ∈ siblings f i) : siblings f x = siblings f i := by
  ext y
  rw [member,member,(member _ _ _).mp h]

theorem separate (hr : LeftInverse f r) [Fintype J] :
    (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun j => siblings f (r j)) := by
  intro j _ k _ h
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact h ((hr j).symm.trans (((member f _ _).mp hx).symm.trans
    (((member f _ _).mp hx').trans (hr k))))

def Transitive : Prop :=
  ∀ i k, f k = f i → ∃ (q : Q) (σ : Equiv.Perm I), σ i = k ∧ A.Rotates q σ

variable (hp : Surjective π) (ht : A.Transitive f)
include hp ht

theorem compatible (B : I → Subgroup G) (h : ∀ i, (B i).map π = (A.put i).range) :
    Permutes (A.upper π) B (A.joint π) (siblings f) := by
  intro i x hx
  obtain ⟨q,σ,he,hq⟩ := ht i x ((member f i x).mp hx)
  obtain ⟨g,rfl⟩ := hp q
  refine ⟨g,σ,A.normalizes π hq,he,?_⟩
  intro l
  apply A.pure π
  rw [conj_map,h l,hq l]

omit [Fintype I] in
theorem move_to {i k : I} (hik : f k = f i) (B : Subgroup G)
    (he : B.map π = (A.put i).range) :
    ∃ g : G, (B.map (MulAut.conj g).toMonoidHom).map π = (A.put k).range := by
  obtain ⟨q,σ,rfl,hq⟩ := ht i k hik
  obtain ⟨g,rfl⟩ := hp q
  exact ⟨g,by rw [conj_map,he,hq i]⟩

end Blocks
end Movement

end GI.LogSquared.Positions
end

