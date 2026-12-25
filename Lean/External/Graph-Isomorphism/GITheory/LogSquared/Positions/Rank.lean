module

public import GITheory.Vector.Source.Transitive.Products

@[expose] public section

/-!
# Simultaneous simple quotient bounds in multiplicative form
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

/-- Every simultaneous simple quotient of the image modulo K has at most
log₂ b coordinates. This condition also works for a nonnormal K. -/
def RankThrough {G : Type} [Group G] (K : Subgroup G) (b : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (p : G →* ∀ i, T i), Surjective p → K ≤ p.ker → 2 ^ Fintype.card I ≤ b

abbrev RankBound (G : Type) [Group G] := RankThrough (⊥ : Subgroup G)

namespace RankThrough
variable {G H : Type} [Group G] [Group H] {K L : Subgroup G} {b c : ℕ}

theorem weaken (h : RankThrough K b) (hk : K ≤ L) (hb : b ≤ c) :
    RankThrough L c := fun _ hp he => (h _ hp (hk.trans he)).trans hb

theorem image (q : G →* H) (hq : Surjective q) (h : RankBound H b) :
    RankThrough q.ker b := by
  intro I _ T _ _ _ _ p hp hk
  obtain ⟨u,hu⟩ := Simple.descend q hq p hk
  apply h u _ bot_le
  intro y
  obtain ⟨x,rfl⟩ := hp y
  exact ⟨q x,hu x⟩

theorem range (q : G →* H) (h : RankBound q.range b) :
    RankThrough q.ker b := by
  rw [← q.ker_rangeRestrict]
  exact image q.rangeRestrict q.rangeRestrict_surjective h

theorem solvable [Group.IsSolvable K] (h : RankThrough K b) [K.Normal] :
    RankBound G b := by
  intro I _ T _ _ _ _ p hp _
  apply h p hp
  apply le_ker
  intro i
  rw [← Subgroup.map_eq_bot_iff]
  refine ((show (K.map (coord p i)).Normal from
    Subgroup.Normal.map inferInstance _ (coord_surjective hp i)).eq_bot_or_eq_top).resolve_right ?_
  intro he
  have hs : Surjective ((coord p i).comp K.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,he]
  exact Group.IsPerfect.not_isSolvable (T i) (Group.isSolvable_of_surjective hs)

theorem trivial (G : Type) [Group G] : RankThrough (⊤ : Subgroup G) 1 := by
  intro I _ T _ _ _ _ p hp hk
  have : IsEmpty I := by
    constructor
    intro i
    obtain ⟨t,ht⟩ := exists_ne (1 : T i)
    obtain ⟨x,hx⟩ := coord_surjective hp i t
    exact ht (hx.symm.trans (congrFun (MonoidHom.mem_ker.mp (hk (mem_top x))) i))
  simp

end RankThrough

end GI.LogSquared.Positions
end

