module

public import GITheory.Position.Forest

@[expose] public section

/-!
# Charging a simple quotient at all its marked nodes

A perfect subgroup escaping the lower endpoint suffices. This can be
the whole minimal normal lift or a smaller perfect subgroup acting on
only a few children at each distinguished node.
-/

noncomputable section
namespace GI.Position

variable {S X ι : Type*} [Group S] {D : Slots S X} {t : ℕ}

theorem truncate_sum (s : Finset ι) (w : ι → ℕ) (h : t ≤ ∑ i ∈ s, w i) :
    t ≤ ∑ i ∈ s, min t (w i) := by
  by_cases he : ∃ i ∈ s, t ≤ w i
  · obtain ⟨i,hi,hw⟩ := he
    exact (min_eq_left hw).symm.le.trans (Finset.single_le_sum (f := fun j => min t (w j)) (fun _ _ => Nat.zero_le _) hi)
  · refine h.trans (Finset.sum_le_sum ?_)
    exact fun i hi => le_min (le_of_not_ge (fun hw => he ⟨i,hi,hw⟩)) le_rfl

namespace Forest

variable [Fintype ι] [Fintype X] (F : Forest D ι)

theorem cover_card [DecidableEq X] {K H : Subgroup S} (h : H ≤ K) :
    (D.support H).card ≤ ∑ i ∈ F.marks K, ((D.support H) ∩ F.region i).card := by
  classical
  have incl : D.support H ⊆ (F.marks K).biUnion (fun i => D.support H ∩ F.region i) := by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp (F.cover K (D.support_mono h hx))
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hi'⟩⟩
  exact (Finset.card_le_card incl).trans Finset.card_biUnion_le

variable {B : Subgroup S} {T : Type*} [Group T] {p : B →* T}

theorem escape (L : Lift p) [Nontrivial T] :
    ¬ L.J.map B.subtype ≤ p.ker.map B.subtype := by
  intro he
  have hk := (Subgroup.map_le_map_iff_of_injective B.subtype_injective).mp he
  exact top_ne_bot (L.onto.symm.trans ((Subgroup.map_eq_bot_iff _).mpr hk))

theorem weight_of_escape [DecidableEq X] (L : Lift p) (hk : D.kernel t ≤ p.ker.map B.subtype)
    {H : Subgroup S} (hp : Group.IsPerfect H) (hs : H ≤ L.J.map B.subtype)
    (he : ¬ H ≤ p.ker.map B.subtype) (w : ι → ℕ)
    (hw : ∀ i ∈ F.marks (L.J.map B.subtype), (D.support H ∩ F.region i).card ≤ w i) :
    t ≤ ∑ i ∈ F.marks (L.J.map B.subtype), min t (w i) := by
  apply truncate_sum
  have h := D.large_of_not_le hp (fun h => he (h.trans hk))
  exact h.le.trans ((F.cover_card hs).trans (Finset.sum_le_sum hw))

theorem weight [Finite S] [IsSimpleGroup T] [Group.IsPerfect T] (L : Lift p)
    (hk : D.kernel t ≤ p.ker.map B.subtype) :
    t ≤ ∑ i ∈ F.marks (L.J.map B.subtype), min t (F.region i).card := by
  classical
  have := L.perfect
  exact F.weight_of_escape L hk (perfect_map B.subtype L.J) le_rfl (escape L)
    (fun i => (F.region i).card) fun _ _ => Finset.card_le_card Finset.inter_subset_right

end Forest
end GI.Position
