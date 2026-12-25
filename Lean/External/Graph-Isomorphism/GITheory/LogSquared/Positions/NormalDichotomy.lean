module

public import GITheory.LogSquared.Positions.Critical
public import GITheory.LogSquared.Positions.AbelianCenter

@[expose] public section

/-!
# Every noncentral normal subgroup in the remaining case acts irreducibly
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
variable [Finite V] {p : J →* T} (h : Critical p)
include h

theorem Critical.centralizer (N : Subgroup J) [N.Normal]
    (hi : Linear.Irreducible (J.subtype.comp N.subtype)) :
    Subgroup.centralizer (N : Set J) ≤ center J := by
  have := h.perfect
  have := irreducible_centralizer N hi
  exact abelian_central h.primitive _

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem Critical.irreducible (N : Subgroup J) [N.Normal] (hn : ¬ N ≤ center J) :
    Linear.Irreducible (J.subtype.comp N.subtype) := by
  apply h.normal N inferInstance
  let C := Subgroup.centralizer (N : Set J)
  by_contra hc
  have hm : C.map p = ⊤ := (show (C.map p).Normal from
    (inferInstance : C.Normal).map p h.onto).eq_bot_or_eq_top.resolve_left
    (mt (Subgroup.map_eq_bot_iff _).mp hc)
  have hi := h.normal C inferInstance (centralizer_killed p hm)
  exact hn (le_centralizer_iff.mp (le_refl C) |>.trans (h.centralizer C hi))

theorem Critical.centralizer_le (N : Subgroup J) [N.Normal] (hn : ¬ N ≤ center J) :
    Subgroup.centralizer (N : Set J) ≤ center J :=
  h.centralizer N (h.irreducible N hn)

end Test

end GI.LogSquared.Positions
end

