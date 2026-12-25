module

public import GITheory.Table.Fixed.Alternating.Core

@[expose] public section

/-!
# The terminal derived subgroup with a uniform stopping bound
-/

noncomputable section
namespace GI.LogSquared.Positions

open Subgroup
namespace Terminal
variable {G : Type} [Group G] (S : Subgroup G) (m : ℕ)

def last := (Subgroup.derivedSeries S m).map S.subtype

theorem last_le : last S m ≤ S := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem contains (Y : Subgroup G) [Group.IsPerfect Y] (h : Y ≤ S) : Y ≤ last S m :=
  GI.Tables.Fixed.Recognition.perfect_in_derived S.subtype Y
    ((Subgroup.subtype_range S).symm ▸ h) m

theorem perfect [Finite G] (h : Nat.card S ≤ 2 ^ m) :
    Group.IsPerfect (last S m) := by
  rw [isPerfect_iff,last,← map_commutator,← Subgroup.derivedSeries_succ,
    derivedSeries_stable h _ (Nat.le_succ _)]

end Terminal

end GI.LogSquared.Positions
end

