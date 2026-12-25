module

public import GIReduce.Vector.Selection.Descent
public import GIReduce.Vector.Selection.Debit

@[expose] public section

/-!
# Roster of translated seeds

The same generating list used for the actual subgroup enumerates the
orbit in the current action. The count is exactly the volume that is
charged in the original hierarchy. Enlargements are deduplicated.
-/

namespace GI.Position.Batches.Mixed.Node

open GI.Tables GI.Selection

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F] (N : Node.{u} G ι P F t)

variable (J : Finset N.X)

def translations : N.Rows :=
  Roster.orbit ((subsets N.A.action).comap N.η) N.R.actual N.R.actual_top J

theorem translations_iff (H : Finset N.X) :
    H ∈ (N.translations J).points ↔ H ∈ images (Subset.action N.positions) ⊤ J := by
  rw [mem_images]
  exact (Roster.image_iff _ N.R.actual N.R.actual_top J H).trans
    ⟨fun ⟨g,hg⟩ => ⟨g,Subgroup.mem_top _,hg⟩,fun ⟨g,_,hg⟩ => ⟨g,hg⟩⟩

theorem translations_count :
    (N.translations J).points.length = volume (Subset.action N.positions) ⊤ J := by
  have he : images (Subset.action N.positions) ⊤ J =
      ((N.translations J).points.toFinset : Set (Finset N.X)) := by
    ext H
    rw [Finset.mem_coe,List.mem_toFinset,N.translations_iff]
  rw [volume,Nat.card_coe_set_eq,he,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (N.translations J).distinct]

def surround : N.Cover := N.enlarge (N.translations J) ⟨J,Roster.center _ _ _ _⟩

theorem surrounds {B : Finset N.X} (hb : B ∈ (N.surround J).p.points) :
    ∃ H ∈ images (Subset.action N.positions) ⊤ J,
      H ⊆ B ∧ B.card ≤ J.card+t ∧ H.card = J.card := by
  obtain ⟨H,hH,I,_,hI,rfl⟩ := (N.enlarged_mem _ _).mp hb
  have hm := (N.translations_iff _ _).mp hH
  obtain ⟨g,_,rfl⟩ := (mem_images _ _ _ _).mp hm
  have hc := Subset.card_act N.positions J g
  exact ⟨_,hm,Finset.subset_union_left,(Finset.card_union_le _ _).trans
    (Nat.add_le_add hc.le hI),hc⟩

theorem surround_count :
    (N.surround J).p.points.length ≤ volume (Subset.action N.positions) ⊤ J * (N.degree+1)^t := by
  rw [← N.translations_count]
  exact N.enlarge_count _ _

end GI.Position.Batches.Mixed.Node
