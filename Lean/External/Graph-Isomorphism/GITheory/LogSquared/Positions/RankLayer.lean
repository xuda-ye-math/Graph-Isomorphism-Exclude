module

public import GITheory.LogSquared.Positions.RankModulo
public import GITheory.LogSquared.Positions.RankCentral

@[expose] public section

/-!
# The normal layer and its centralizer absorb disjoint lists of simple factors
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

variable {G : Type} [Group G]

def Narrow (M : Subgroup G) (m : ℕ) : Prop :=
  Nat.card M ≤ m^2 ∨
  ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S) (_ : Group.IsPerfect S)
    (A : Type) (_ : Finite A) (_ : Nonempty A), Nonempty (M ≃* (A → S)) ∧ Nat.card A ≤ m^2

theorem cost [Finite G] {M : Subgroup G} [M.Normal]
    (hn : MinimalNormal M) (p : G →* ∀ i, T i) (hp : Surjective p)
    (hM : M ≤ p.ker) (hZ : centralizer (M : Set G) ≤ p.ker) (main : CFSG)
    {m : ℕ} (hm : 2 ≤ m) (ha : Narrow M m) : Expense T m := by
  rcases ha with h | ⟨S,_,_,_,_,A,_,_,⟨e⟩,h⟩
  · exact orbit_cost hn p hp hZ main hm h
  exact power_cost e hn p hp hM hZ main hm h

abbrev proj (G : Type) [Group G] := QuotientGroup.mk' (center G)
abbrev lift (M : Subgroup (G ⧸ center G)) := M.comap (proj G)
abbrev fixed (M : Subgroup (G ⧸ center G)) := centralizer (lift M : Set G)

variable (p : G →* ∀ i, T i) (hp : Surjective p)
include hp

omit [Fintype I] [∀ i, Finite (T i)] in
theorem choose_layer [Finite G] (hk : ¬ p.ker ≤ center G) :
    ∃ M : Subgroup (G ⧸ center G), ∃ _ : M.Normal, MinimalNormal M ∧ lift M ≤ p.ker := by
  have hz : center G ≤ p.ker := by
    apply le_ker
    intro i a ha
    have he : coord p i a ∈ center (T i) := by
      apply mem_center_iff.mpr
      intro t
      obtain ⟨x,rfl⟩ := coord_surjective hp i t
      rw [← map_mul,← map_mul,mem_center_iff.mp ha x]
    rwa [Simple.center_bot] at he
  have he : p.ker.map (proj G) ≠ ⊥ :=
    mt (Subgroup.map_eq_bot_iff _).mp (fun h => hk (h.trans (QuotientGroup.ker_mk' _).le))
  have := p.normal_ker.map (proj G) (QuotientGroup.mk'_surjective _)
  obtain ⟨M,hM,hle,hn⟩ := exists_minimalNormal _ he
  refine ⟨M,hM,hn,le_trans (comap_mono (f := proj G) hle) ?_⟩
  rw [comap_map_eq]
  exact sup_le le_rfl ((QuotientGroup.ker_mk' _).le.trans hz)

theorem combine [Finite G] (main : CFSG) {M : Subgroup (G ⧸ center G)} [M.Normal]
    (hn : MinimalNormal M) (hk : lift M ≤ p.ker)
    {m s w : ℕ} (hm : 2 ≤ m) (hs : 0 < s) (hw : 12 ≤ w) (hb : Nat.clog 2 cap ≤ w)
    (ha : Narrow M m) (hl : ProfileBound (fixed M) s exponent w) :
    Profile T (m*s) exponent w := by
  classical
  let P := fun i => fixed M ≤ (coord p i).ker
  let Q := fun i => ¬ P i
  obtain ⟨q,hq,hM,hZ⟩ := descend (proj G) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _).le M _ (project_surjective hp P)
    (le_ker fun i _ h => congrFun (MonoidHom.mem_ker.mp (hk h)) i.val)
    (le_ker fun i => i.property)
  have he := cost hn q hq hM hZ main hm ha
  have hQ (i : Subtype Q) : (fixed M).map (coord p i.val) = ⊤ :=
    ((inferInstance : (fixed M).Normal).map _ (coord_surjective hp i.val)).eq_bot_or_eq_top.resolve_left
      (mt (Subgroup.map_eq_bot_iff _).mp i.property)
  exact Profile.combine P (by omega) hs hw hb he.count (fun i h => he.small ⟨i,h⟩)
    (hl _ (normal_surjective (project_surjective hp Q) (fixed M) hQ))

end RankLayer

end GI.LogSquared.Positions
end

