module

public import GITheory.Table.Label.Bisect

@[expose] public section

/-!
# Pulling a cluster split back to the active points

Both pieces are nonempty because the cut is made on the occupied
clusters. The point action need not be transitive on a cluster or on
the active set.
-/

namespace GI.Tables.Label

variable {H : Type} [Group H] {n m : ℕ} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {M T : Subgroup H} {A : Finset (Fin n)} (p : Layer ρ σ)

theorem Preserves.image (h : Preserves ρ M A) : Preserves σ M (A.image p.parent) := by
  apply preserves_of_act
  intro g hg y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨_,h.act_mem hx hg,p.respects x g⟩

theorem stabilizes_image {C : Finset (Fin m)} (hc : C ⊆ A.image p.parent) :
    T ⊓ ρ.atPoints A ≤ (Subset.action σ).stabilizer C := by
  apply preserves_of_fixed
  intro g hg
  rw [σ.mem_atPoints]
  intro b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hc hb)
  rw [← p.respects,(ρ.mem_atPoints _ _).mp hg.2 _ hx]

namespace Cut

variable (u : Cut (A.image p.parent))

def liftPart := A.filter fun x => p.parent x ∈ u.part

theorem image_first : (u.liftPart p).image p.parent = u.part := by
  ext j
  constructor
  · intro hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hx).2
  · intro hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (u.sub hj)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hx,hj⟩,rfl⟩

theorem image_last : (A \ u.liftPart p).image p.parent = A.image p.parent \ u.part := by
  ext j
  constructor
  · intro hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ha,
      fun he => hb (Finset.mem_filter.mpr ⟨ha,he⟩)⟩
  · intro hj
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,
      fun he => hb (Finset.mem_filter.mp he).2⟩,rfl⟩

def lift : Cut A where
  part := u.liftPart p
  sub := Finset.filter_subset _ _
  first := by
    apply le_trans _ (Finset.card_image_le (f := p.parent))
    rw [u.image_first]
    exact u.first
  last := by
    apply le_trans _ (Finset.card_image_le (f := p.parent))
    rw [u.image_last]
    exact u.last

theorem stable_lift (h : Preserves ρ M A) :
    Preserves ρ (M ⊓ (Subset.action σ).stabilizer u.part) (u.lift p).part := by
  apply preserves_of_act
  intro g hg x hx
  obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨h.act_mem hx hg.1,?_⟩
  rw [p.respects]
  exact (show Preserves σ ((Subset.action σ).stabilizer u.part) u.part from le_rfl).act_mem hb hg.2

end Cut

end GI.Tables.Label
