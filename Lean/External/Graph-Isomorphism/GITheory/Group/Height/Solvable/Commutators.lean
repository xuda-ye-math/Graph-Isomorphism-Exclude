module

public import GITheory.Group.Height.Subquotient

@[expose] public section

/-!
# Doubling the descent along a normal series

If the m-th derived subgroup decreases every nontrivial normal
subgroup by at least one unit of volume under commutation, each
further derived step doubles that decrease.
-/

namespace GI.Height.Derived

open Subgroup

universe u

variable {G : Type u} [Group G]

theorem double (A E : Subgroup G) [A.Normal] [E.Normal] :
    ⁅⁅A,A⁆,E⁆ ≤ ⁅A,⁅A,E⁆⁆ := by
  let N := ⁅A,⁅A,E⁆⁆
  let q := QuotientGroup.mk' N
  have he : N.map q = ⊥ := N.map_eq_bot_iff.mpr (QuotientGroup.ker_mk' N).ge
  have h1 : ⁅⁅A.map q,E.map q⁆,A.map q⁆ = ⊥ := by
    rw [commutator_comm ⁅A.map q,E.map q⁆,← map_commutator,← map_commutator]
    exact he
  have h2 : ⁅⁅E.map q,A.map q⁆,A.map q⁆ = ⊥ := by
    rw [commutator_comm (E.map q) (A.map q)]
    exact h1
  have h : ⁅⁅A,A⁆,E⁆.map q = ⊥ := by
    rw [map_commutator,map_commutator]
    exact commutator_commutator_eq_bot_of_rotate h1 h2
  exact ((Subgroup.map_eq_bot_iff _).mp h).trans (QuotientGroup.ker_mk' N).le

variable [Finite G] {m : ℕ}

def Drops (G : Type u) [Group G] [Finite G] (m : ℕ) :=
  ∀ (E : Subgroup G) [E.Normal], volume (⁅Subgroup.derivedSeries G m,E⁆ : Subgroup G) ≤ volume E - 1

theorem descend (h : Drops G m) (k : ℕ) (E : Subgroup G) [E.Normal] :
    volume (⁅Subgroup.derivedSeries G (m+k),E⁆ : Subgroup G) ≤ volume E - 2^k := by
  induction k generalizing E with
  | zero => simpa using h E
  | succ k ih =>
    rw [← Nat.add_assoc,Subgroup.derivedSeries_succ,pow_succ, Nat.mul_two,← Nat.sub_sub]
    exact (volume.injective _ (inclusion_injective (double (Subgroup.derivedSeries G (m+k)) E))).trans
      ((ih ⁅Subgroup.derivedSeries G (m+k),E⁆).trans (Nat.sub_le_sub_right (ih E) _))

theorem killed (h : Drops G m) {k : ℕ} (hk : volume G ≤ 2^k) :
    Subgroup.derivedSeries G (m+k+1) = ⊥ := by
  rw [Subgroup.derivedSeries_succ]
  have he := descend h k (⊤ : Subgroup G)
  rw [volume.congr Subgroup.topEquiv, Nat.sub_eq_zero_of_le hk] at he
  apply bot_unique
  refine (commutator_mono le_rfl le_top).trans ?_
  by_contra hn
  have : Nontrivial (⁅Subgroup.derivedSeries G (m+k), (⊤ : Subgroup G)⁆ : Subgroup G) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr (fun he => hn he.le)
  exact (volume.pos _).not_ge he

end GI.Height.Derived

