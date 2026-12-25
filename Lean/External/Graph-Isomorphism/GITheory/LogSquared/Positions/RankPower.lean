module

public import GITheory.LogSquared.Positions.RankOuter
public import GITheory.LogSquared.Positions.RankRules

@[expose] public section

/-!
# Charging the position action and one outer section together
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open GI.Simple
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

variable {G : Type} [Group G] {M : Subgroup G} [M.Normal]

def cap := max 1 outerCap

def exponent := 2 * RankThrough.permExponent + Nat.clog 2 cap

structure Expense {I : Type} [Fintype I] (T : I → Type) [∀ i, Group (T i)] (m : ℕ) : Prop where
  count : 2 ^ Fintype.card I ≤ m ^ exponent
  small : ∀ i, minIndex (T i) ≤ max cap (m^2)

theorem absorb {m : ℕ} (hm : 2 ≤ m) :
    (m^2)^RankThrough.permExponent * cap ≤ m^exponent := by
  rw [exponent,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ ((Nat.le_pow_clog (by decide : 1 < 2) cap).trans
    (Nat.pow_le_pow_left hm _))

theorem power_cost {S A : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    [Finite A] [Nonempty A] (e : M ≃* (A → S)) (hn : MinimalNormal M)
    (p : G →* ∀ i, T i) (hp : Surjective p) (hM : M ≤ p.ker)
    (hZ : centralizer (M : Set G) ≤ p.ker) (main : CFSG)
    {m : ℕ} (hm : 2 ≤ m) (ha : Nat.card A ≤ m^2) : Expense T m := by
  classical
  let P := fun i => (indexPerm e).ker ≤ (coord p i).ker
  let Q := fun i => ¬ P i
  have ho : Nat.card (∀ i : Subtype Q, T i.val) ≤ cap :=
    outer_card main (outer_section e hn p hp hM hZ)
  constructor
  · rw [RankThrough.partition P]
    have hr := RankThrough.transitive (indexPerm e) main (positions_transitive e hn)
      _ (project_surjective hp P) (le_ker fun i => i.property)
    exact (Nat.mul_le_mul (hr.trans (Nat.pow_le_pow_left ha _))
      (card_floor.trans ho)).trans (absorb hm)
  intro i
  by_cases hi : P i
  · exact le_max_of_le_right ((RankThrough.degree _ _ (coord_surjective hp i) hi).trans ha)
  have hu := coord_surjective
    (show Surjective (MonoidHom.id (∀ j : Subtype Q, T j.val)) from fun x => ⟨x,rfl⟩)
    (⟨i,hi⟩ : Subtype Q)
  exact le_max_of_le_left (minIndex_le_card.trans
    ((Nat.card_le_card_of_surjective _ hu).trans ho))

end RankLayer

end GI.LogSquared.Positions
end

