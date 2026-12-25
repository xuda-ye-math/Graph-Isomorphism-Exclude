module

public import GITheory.Group.Height.Imprimitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Linear mass bound for permutation groups

An image containing the alternating group spends its capped cost
and at most one unit for the sign. Every other image has two further
units to spare, which will ensure a strict decrease on proper
subgroups of a capped simple factor.
-/

namespace GI.Height.mass

open GI.RightAction GI.Primitive Equiv

universe u

variable {X : Type u}

theorem giant [Fintype X] [DecidableEq X] (H : Subgroup (Perm X))
    (hx : 5 ≤ Nat.card X) (ha : alternatingGroup X ≤ H) :
    mass H + 2 ≤ 256 * (Nat.card X - 1) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have := alternatingGroup.isSimpleGroup hx
  let A := (alternatingGroup X).subgroupOf H
  let e : A ≃* alternatingGroup X := Subgroup.subgroupOfEquivOfLe ha
  have hc : Nat.card (H ⧸ A) ≤ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := A))
    rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup A,
      Nat.card_congr e.toEquiv,two_mul_nat_card_alternatingGroup]
    exact H.card_le_card_group
  have hb : mass (H ⧸ A) ≤ 1 :=
    (le_log _).trans ((Nat.log_mono_right hc).trans (by decide))
  have hw := basic_alt hx (Finite.equivFin X).altCongrHom
  rw [quotient A,congr e,simple (alternatingGroup X)]
  unfold altCost at hw
  omega

theorem missing_step [Fintype X] [DecidableEq X] (H : Subgroup (Perm X))
    (hx : 2 ≤ Nat.card X) (ha : ¬ alternatingGroup X ≤ H)
    (ih : ∀ {Y : Type u} [Finite Y] (K : Subgroup (Perm Y)), Nat.card Y < Nat.card X →
      2 ≤ Nat.card Y → mass K + 2 ≤ 256 * (Nat.card Y - 1)) :
    mass H + 4 ≤ 256 * (Nat.card X - 1) := by
  rcases subsingleton_or_nontrivial H with hs|hn
  · rw [zero]; omega
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hx
  have hf : Function.Injective (action H).toPerm := by
    rw [toPerm_ofPerm]
    exact H.subtype_injective
  rcases (action H).primitive_or_partition (MonoidHom.id H) Function.surjective_id
      (by rw [MonoidHom.ker_eq_bot _ hf];exact bot_le) with hp|⟨r,hr,hb,ht⟩
  · have ho := GI.Primitive.order hp ha
    rw [← Nat.card_eq_fintype_card (α := X)] at ho
    have hw := (le_log H).trans (Nat.log_mono_right ho)
    rw [Nat.log_pow (by decide)] at hw
    omega
  exact imprimitive hr hf hb ht ih

theorem permutation_strong {X : Type u} [Finite X] (H : Subgroup (Perm X)) (hx : 2 ≤ Nat.card X) :
    mass H + 2 ≤ 256 * (Nat.card X - 1) := by
  classical
  have := Fintype.ofFinite X
  by_cases hs : Nat.card X < 5
  · have h := H.card_le_card_group
    rw [Nat.card_perm] at h
    have hw := (le_log H).trans (Nat.log_mono_right (h.trans (Nat.factorial_le (show Nat.card X ≤ 4 by omega))))
    have : Nat.log 2 (Nat.factorial 4) = 4 := by decide
    omega
  by_cases ha : alternatingGroup X ≤ H
  · exact giant H (by omega) ha
  refine (Nat.add_le_add_left (by decide : 2 ≤ 4) _).trans
    (missing_step H hx ha ?_)
  intro Y _ K hk hn
  exact permutation_strong K hn
termination_by Nat.card X
decreasing_by exact hk

theorem permutation [Finite X] (H : Subgroup (Perm X)) :
    mass H ≤ 256 * (Nat.card X - 1) := by
  by_cases hx : 2 ≤ Nat.card X
  · exact (Nat.le_add_right _ 2).trans (permutation_strong H hx)
  rw [small_degree H (by omega)]
  exact Nat.zero_le _

theorem missing [Fintype X] [DecidableEq X] (H : Subgroup (Perm X))
    (hx : 2 ≤ Nat.card X) (ha : ¬ alternatingGroup X ≤ H) :
    mass H + 4 ≤ 256 * (Nat.card X - 1) :=
  missing_step H hx ha fun K _ h => permutation_strong K h

end GI.Height.mass
