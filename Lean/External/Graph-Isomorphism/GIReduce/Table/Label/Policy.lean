module

public import GIReduce.Table.Label.Natural

@[expose] public section

/-!
# Two explicit structural inputs for label matching

One may supply a bound on the orders of the local permutation images
or a bound on the cluster sizes. In both cases the comparison in the
terminal program chooses a method no more expensive than the supplied
bound. The structural constructor uses no service replies.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A : Finset (Fin n)} {M K T : Subgroup H} {p : Layer ρ σ}

inductive Policy (p : Layer ρ σ) (u : ℕ) : Type where
  | listed (h : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)
  | natural (h : ∀ j, (p.children j).points.length ≤ u)

def allowance (m u : ℕ) := 2 ^ (3 * m + 3 * u)

theorem allowance_clusters : 2 ^ m ≤ allowance m u :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem allowance_local : 2 ^ u ≤ allowance m u :=
  Nat.pow_le_pow_right (by decide) (by omega)

namespace Policy

variable (mode : Policy p u) (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W)

include mode hs hn hw in
theorem limits : Limits p s d W := by
  refine ⟨hs,hn,allowance_clusters.trans hw,fun j _ => ?_⟩
  have hu := allowance_local.trans hw
  cases mode with
  | listed ho => exact min_le_of_left_le ((ho j).trans hu)
  | natural hp =>
    exact min_le_of_right_le ((Nat.pow_le_pow_right (by decide) (hp j)).trans hu)

def build (S : Scope R H) (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (allowance m u) :=
  let hv : (A.image p.parent).card ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
  let hu := allowance_local.trans hw
  let h : Limits p s d W := mode.limits hs hn hw
  match mode with
  | .listed ho => (z.sparse S p h hu ho ha).enlarge (Nat.pow_le_pow_right (by decide)
      (show 3 * ((A.image p.parent).card - 1) + u ≤ 3 * m + 3 * u by omega))
  | .natural hp => (z.natural S p h hu hp ha).enlarge (Nat.pow_le_pow_right (by decide)
      (show 3 * ((A.image p.parent).card - 1) + 3 * u ≤ 3 * m + 3 * u by omega))

end Policy

end GI.Tables.Label
