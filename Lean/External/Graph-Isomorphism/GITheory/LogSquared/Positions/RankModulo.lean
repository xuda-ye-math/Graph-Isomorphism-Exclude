module

public import GITheory.LogSquared.Positions.RankDelete
public import GITheory.LogSquared.Positions.RankOrbit

@[expose] public section

/-!
# Passing a perfect quotient through the centralizer modulo the center
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
variable {G H : Type} [Group G] [Group H] (π : G →* H)
    (hπ : Surjective π) (hz : π.ker ≤ center G)
    (M : Subgroup H) [M.Normal]

omit [M.Normal] in
include hz in
theorem shifts :
    let K := (centralizer (M : Set H)).comap π
    ⁅K,K⁆ ≤ centralizer (M.comap π : Set G) := by
  intro K
  let N := M.comap π
  have he : ⁅N,K⁆ ≤ center G := by
    apply le_trans _ hz
    rw [← Subgroup.map_eq_bot_iff,map_commutator,commutator_eq_bot_iff_le_centralizer]
    apply le_centralizer_iff.mpr
    exact (map_comap_le _ _).trans (centralizer_le (show (N.map π : Set H) ⊆ M from
      map_comap_le _ _))
  have h : ⁅⁅N,K⁆,K⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (he.trans (center_le_centralizer _))
  have h' : ⁅⁅K,N⁆,K⁆ = ⊥ := by rw [commutator_comm K N,h]
  exact commutator_eq_bot_iff_le_centralizer.mp (commutator_commutator_eq_bot_of_rotate h' h)

include hz
theorem kill {S : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    (p : G →* S) (hp : Surjective p)
    (hc : centralizer (M.comap π : Set G) ≤ p.ker) :
    (centralizer (M : Set H)).comap π ≤ p.ker := by
  let K := (centralizer (M : Set H)).comap π
  by_contra hh
  have h : K.map p = ⊤ :=
    ((inferInstance : K.Normal).map p hp).eq_bot_or_eq_top.resolve_left
      (mt (Subgroup.map_eq_bot_iff _).mp hh)
  have e := (Subgroup.map_eq_bot_iff _).mpr ((shifts π hz M).trans hc)
  change ⁅K,K⁆.map p = ⊥ at e
  rw [map_commutator,h,← commutator_def,Group.IsPerfect.commutator_eq_top] at e
  exact top_ne_bot e

variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

include hπ
omit [Fintype I] [∀ i, Finite (T i)] in
theorem descend (p : G →* ∀ i, T i) (hp : Surjective p)
    (hm : M.comap π ≤ p.ker) (hc : centralizer (M.comap π : Set G) ≤ p.ker) :
    ∃ q : H →* ∀ i, T i, Surjective q ∧ M ≤ q.ker ∧ centralizer (M : Set H) ≤ q.ker := by
  obtain ⟨q,hq⟩ := Simple.descend π hπ p ((π.ker_le_comap M).trans hm)
  refine ⟨q,fun t => ?_,?_,?_⟩
  · obtain ⟨g,rfl⟩ := hp t
    exact ⟨_,hq g⟩
  · intro x hx
    obtain ⟨g,rfl⟩ := hπ x
    exact (hq g).trans (hm hx)
  · apply le_ker
    intro i x hx
    obtain ⟨g,rfl⟩ := hπ x
    exact (congrFun (hq g) i).trans (kill π hz M _ (coord_surjective hp i)
      (fun _ h => congrFun (MonoidHom.mem_ker.mp (hc h)) i) hx)

end RankLayer

end GI.LogSquared.Positions
end

