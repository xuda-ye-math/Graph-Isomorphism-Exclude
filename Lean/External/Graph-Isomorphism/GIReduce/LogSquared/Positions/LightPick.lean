module

public import GIReduce.LogSquared.Positions.LightNode

@[expose] public section

/-!
# Batch selection by maximal width for at most u positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module
namespace LightTree
variable {G P ι F : Type} [Group G] [DecidableEq ι] [Field F]
    (w : ι → ℕ) (u : ℕ) (N : Node.{0} G ι P F (Chart.lightCap u))

def peak := Finset.univ.sup (fun x => w (N.A.color x))

theorem peak_ge (x : N.X) : w (N.A.color x) ≤ peak w u N :=
  Finset.le_sup (f := fun x => w (N.A.color x)) (Finset.mem_univ x)

def layer := Finset.univ.filter fun x => w (N.A.color x) = peak w u N

theorem layer_iff (x : N.X) : x ∈ layer w u N ↔ w (N.A.color x) = peak w u N := by
  simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and]

def quota := roundUp u ((peak w u N + 1)^2)
def takeCount := min (layer w u N).card (quota w u N)
def seed := N.R.positionsDomain.first (layer w u N) (takeCount w u N)
def seeds : N.Rows :=
  Roster.orbit ((subsets N.A.action).comap N.η) N.R.actual N.R.actual_top (seed w u N)

theorem seed_size : (seed w u N).card = takeCount w u N :=
  N.R.positionsDomain.first_card _ (min_le_left _ _)

theorem subset_layer (B : Finset N.X) (hb : B ∈ (seeds w u N).points) :
    B ⊆ layer w u N ∧ B.card = takeCount w u N := by
  obtain ⟨g,rfl⟩ := (Roster.image_iff _ _ N.R.actual_top (seed w u N) B).mp hb
  refine ⟨?_,(N.act_card _ g).trans (seed_size w u N)⟩
  intro x hx
  have hi := (subsets_mem N.A.action (seed w u N) (N.η g) x).mp hx
  have hh := (layer_iff w u N _).mp (N.R.positionsDomain.first_subset _ _ hi)
  rwa [layer_iff,← N.A.color_eq (N.η g) x]

theorem present : ∃ B, B ∈ (seeds w u N).points :=
  ⟨_,Roster.center _ _ _ _⟩

def cover : N.Cover := N.enlarge (seeds w u N) (present w u N)

theorem parts (B : Finset N.X) (hb : B ∈ (cover w u N).p.points) :
    ∃ J ⊆ B, J ⊆ layer w u N ∧ J.card = takeCount w u N ∧
    (B \ J).card ≤ Chart.lightCap u := by
  obtain ⟨J,hJ,I,_,hi,rfl⟩ := (N.enlarged_mem _ B).mp hb
  obtain ⟨hj,hk⟩ := subset_layer w u N J hJ
  refine ⟨J,Finset.subset_union_left,hj,hk,(Finset.card_le_card ?_).trans hi⟩
  intro x hx
  exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2

end LightTree

end Mixed
end GI.LogSquared.Positions
end

