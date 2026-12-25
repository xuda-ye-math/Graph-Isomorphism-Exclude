module

public import GITheory.LogSquared.Positions.Rank
public import GITheory.Group.Simple.BlockAction

@[expose] public section

/-!
# Normal sections and families of actions with a common kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankThrough
variable {G : Type} [Group G] {K L : Subgroup G} {b c : ℕ}

theorem partition {I : Type} [Fintype I] (P : I → Prop)
    [Fintype (Subtype P)] [Fintype {i // ¬ P i}] :
    2 ^ Fintype.card I =
      (2:ℕ) ^ Fintype.card (Subtype P) * 2 ^ Fintype.card {i // ¬ P i} := by
  rw [← pow_add,Fintype.card_subtype_compl P,Nat.add_sub_of_le (Fintype.card_subtype_le P)]

theorem inf [K.Normal] [L.Normal] (hk : RankThrough K b) (hl : RankThrough L c) :
    RankThrough (K ⊓ L) (b*c) := by
  classical
  intro I _ T _ _ _ _ p hp he
  let P := fun i => K ≤ (coord p i).ker
  rw [partition P]
  refine Nat.mul_le_mul (hk _ (project_surjective hp P) (le_ker (fun i => i.property)))
    (hl _ (project_surjective hp (fun i => ¬ P i)) (le_ker ?_))
  intro i
  apply Simple.kill_of_inf (coord p i.val) L K
  · exact ((show (K.map (coord p i.val)).Normal from
      Normal.map inferInstance _ (coord_surjective hp _)).eq_bot_or_eq_top).resolve_left
      (mt (Subgroup.map_eq_bot_iff _).mp i.property)
  rw [inf_comm]
  exact fun _ h => congrFun (MonoidHom.mem_ker.mp (he h)) _

theorem normal [K.Normal] (hk : RankThrough K b) (hl : RankBound K c) :
    RankBound G (b*c) := by
  classical
  intro I _ T _ _ _ _ p hp _
  let P := fun i => K ≤ (coord p i).ker
  rw [partition P]
  refine Nat.mul_le_mul (hk _ (project_surjective hp P) (le_ker (fun i => i.property)))
    (hl _ (normal_surjective (project_surjective hp (fun i => ¬ P i)) K ?_) bot_le)
  intro i
  exact ((show (K.map (coord p i.val)).Normal from
    Normal.map inferInstance _ (coord_surjective hp _)).eq_bot_or_eq_top).resolve_left
    (mt (Subgroup.map_eq_bot_iff _).mp i.property)

theorem family {I : Type} (N : I → Subgroup G) [∀ i, (N i).Normal]
    (w : I → ℕ) (h : ∀ i, RankThrough (N i) (w i)) (s : Finset I) :
    RankThrough (⨅ i ∈ s, N i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.notMem_empty,iInf_false,iInf_top]
    exact trivial G
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have e : (⨅ j ∈ insert i s, N j) = N i ⊓ ⨅ j ∈ s, N j := by
      change (⨅ j ∈ ((insert i s : Finset I) : Set I), N j) = _
      rw [Finset.coe_insert,iInf_insert]
      rfl
    rw [e]
    have : (⨅ j ∈ s, N j).Normal :=
      normal_iInf_normal (fun j => normal_iInf_normal (fun _ => inferInstance))
    intro J _ T _ _ _ _ p hp hk
    exact inf (K := N i) (L := ⨅ j ∈ s, N j) (b := w i)
      (c := ∏ j ∈ s, w j) (h i) ih p hp hk

end RankThrough

end GI.LogSquared.Positions
end

