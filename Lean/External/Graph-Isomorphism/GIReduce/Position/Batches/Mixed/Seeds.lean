module

public import GIReduce.Position.Batches.Mixed.Covers

@[expose] public section

/-!
# A concrete orbit of seeds and the ordinary recursion

Take the requested number of positions in the supplied order, or all
remaining positions when fewer remain. Close the seed under the actual
position action. Every enlarged batch removes at least that many points.
-/

namespace GI.Position.Batches.Mixed

open Tables

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι] [Field F]

namespace Node

variable (N : Node.{u} G ι P F t) (b : ℕ)

def seed : Finset N.X := N.R.positionsDomain.first Finset.univ (min N.degree b)

theorem seed_card : (N.seed b).card = min N.degree b :=
  N.R.positionsDomain.first_card _ (by rw [Finset.card_univ]; exact min_le_left _ _)

def seeds : N.Rows :=
  Roster.orbit ((subsets N.A.action).comap N.η) N.R.actual N.R.actual_top (N.seed b)

theorem seed_mem : N.seed b ∈ (N.seeds b).points := Roster.center _ _ _ _

theorem seed_size (B : Finset N.X) (hB : B ∈ (N.seeds b).points) :
    B.card = min N.degree b := by
  obtain ⟨g,rfl⟩ := (Roster.image_iff _ _ N.R.actual_top (N.seed b) B).mp hB
  exact (N.act_card _ g).trans (N.seed_card b)

theorem seeds_count :
    (N.seeds b).points.length ≤ N.degree.choose (min N.degree b) := by
  rw [← List.toFinset_card_of_nodup (N.seeds b).distinct]
  have h : (N.seeds b).points.toFinset ⊆ Finset.univ.powersetCard (min N.degree b) :=
    fun _ hB => Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,N.seed_size b _ (List.mem_toFinset.mp hB)⟩
  exact (Finset.card_le_card h).trans (by rw [Finset.card_powersetCard,Finset.card_univ])

def batches : N.Cover := N.enlarge (N.seeds b) ⟨_,N.seed_mem b⟩

theorem batches_size (B : Finset N.X) (hB : B ∈ (N.batches b).p.points) :
    min N.degree b ≤ B.card ∧ B.card ≤ b+t := by
  obtain ⟨h₁,h₂⟩ := N.enlarge_size _ _ (N.seed_size b) B hB
  exact ⟨h₁,h₂.trans (Nat.add_le_add_right (min_le_right _ _) _)⟩

theorem batches_count :
    (N.batches b).p.points.length ≤
      N.degree.choose (min N.degree b) * (N.degree+1)^t :=
  (N.enlarge_count _ _).trans (Nat.mul_le_mul_right _ (N.seeds_count b))

end Node

namespace Recipe

variable [Fintype P] [DecidableEq P] [DecidableEq F]

noncomputable def ordinary (b : ℕ) : Recipe.{u} G ι P F t where
  cover N := N.batches b
  basis N C i q _ := N.defaultCoefficients C.p i q

end Recipe

end GI.Position.Batches.Mixed
