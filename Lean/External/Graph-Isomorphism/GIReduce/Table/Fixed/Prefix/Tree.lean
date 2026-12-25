module

public import GIReduce.Table.Fixed.Split.Count
public import GITheory.Group.Services.Radical

@[expose] public section

/-!
# Refining just the interval below a chosen normal subgroup

The tree stores a chief series of the requested interval. No split is
made strictly above its upper endpoint. The cost bound needs the order
of the top group only, even when the entire ambient image is very large.
-/

namespace GI.Tables.Fixed

open GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k}

namespace Node

variable (B U : Node x)

theorem width_le_card (h : B.group ≤ U.group) : B.width U ≤ Nat.card U.group := by
  rw [B.width_exact U h, ← B.card_mul U h]
  exact Nat.le_mul_of_pos_left _ Nat.card_pos

theorem two_le_width (h : B.group < U.group) : 2 ≤ B.width U := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B.group))
  rw [B.width_exact U h.le, B.card_mul U h.le, mul_comm]
  exact subgroup_doubles h

theorem chief_abelian (h : ChiefStep B.group U.group) (hu : Group.IsSolvable U.group) :
    IsMulCommutative (sectionGroup B.group U.group) := by
  let _ := section_normal (B := B.group) (U := U.group)
  let q := QuotientGroup.mk' B.group
  have : Group.IsSolvable (sectionGroup B.group U.group) :=
    Group.isSolvable_of_surjective (q.subgroupMap_surjective U.group)
  exact h.section_minimal.abelian_of_solvable

end Node

inductive Prefix {d k : ℕ} {x : ImageTask d k} : Node x → Node x → Type
  | one {B U : Node x} (h : ChiefStep B.group U.group) : Prefix B U
  | join {B V U : Node x} (low : Prefix B V) (high : Prefix V U) : Prefix B U

theorem Prefix.strict {B U : Node x} (T : Prefix B U) : B.group < U.group := by
  induction T with
  | one h => exact h.strict
  | join _ _ hl hu => exact hl.trans hu

namespace Splitter

variable (D : Splitter d k) (x : ImageTask d k)

def refineBelow (B U : Node x) (h : B.group < U.group) : Prefix B U × ℕ :=
  let (v, cost) := D.ask x B U h
  match v with
  | .chief he => (.one he, cost)
  | .split M hl hu =>
    let (high, z) := refineBelow M U hu
    let (low, w) := refineBelow B M hl
    (.join low high, cost + z + w)
termination_by U.rank - B.rank
decreasing_by
  all_goals
    have := B.rank_mono M hl
    have := M.rank_mono U hu
    omega

variable {C cap : ℕ}
    (hp : ∀ (B U : Node x) (h : B.group < U.group),
      B.EligibleAt U cap → (D.ask x B U h).2 ≤ C)

include hp in
theorem prefix_cost (B U : Node x) (h : B.group < U.group) (hs : Nat.card U.group ≤ cap) :
    (D.refineBelow x B U h).2 + C ≤ (U.rank - B.rank) * 2 * C := by
  induction B, U, h using refineBelow.induct D x with
  | case1 B U h cost he hq =>
    have hc := hp _ _ h (fun _ => (B.width_le_card U h.le).trans hs)
    rw [hq] at hc
    rw [refineBelow,hq]
    apply le_trans (Nat.add_le_add_right hc _)
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (B.rank_mono U h)))
  | case2 B U h cost M hl hu a z hy b w hw hq ih₁ ih₂ =>
    have hc := hp _ _ h (fun _ => (B.width_le_card U h.le).trans hs)
    rw [hq] at hc
    rw [hy] at ih₁
    rw [hw] at ih₂
    specialize ih₁ hs
    specialize ih₂ ((Subgroup.card_le_of_le hu.le).trans hs)
    rw [refineBelow,hq]
    simp only [hy,hw]
    have h₁ := B.rank_mono M hl
    have h₂ := M.rank_mono U hu
    have he : U.rank - B.rank = (U.rank - M.rank) + (M.rank - B.rank) := by omega
    rw [he, Nat.add_mul, Nat.add_mul]
    exact le_trans (by dsimp only at hc; omega : cost + z + w + C ≤ z + C + (w + C))
      (Nat.add_le_add ih₁ ih₂)

end Splitter
end GI.Tables.Fixed
