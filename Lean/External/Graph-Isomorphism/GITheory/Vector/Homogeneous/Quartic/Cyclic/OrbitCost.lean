module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Conjugates
public import GITheory.Table.BoundedWork

@[expose] public section

/-!
# The orbit work of simultaneous conjugation constraints

The ledger follows the intermediate generator lists through the same
bounded Schreier calls as the search. Each query is charged at a supplied
rate, and each output letter is charged for compression separately.
-/

namespace GI.Quartic

open GI.Service GI.Tables.Bounded

variable {H Y X : Type} [Group H] [DecidableEq H] [DecidableEq X] [Fintype X]
    [DecidableEq Y] (D : Domain H X) (ρ : RightAction H Y) (cap rate compress : ℕ)

def fixManyCost : List Y → List H → ℕ
  | [],_ => 0
  | x::xs,s =>
    let t := (stabilize ρ x s cap).getD []
    (work ρ x s cap * rate + t.length * compress) + fixManyCost xs (D.reduce t)

def fixReserve (cap rate compress k : ℕ) :=
  reserve cap k * rate + cap * (1 + 2*k) * compress

theorem fixMany_priced (hc : 1 ≤ cap) (xs : List Y) (s : List H)
    (hs : s.length ≤ Fintype.card X ^ 2) :
    fixManyCost D ρ cap rate compress xs s ≤
      xs.length * fixReserve cap rate compress (Fintype.card X ^ 2) := by
  induction xs generalizing s with
  | nil => simp [fixManyCost]
  | cons x xs ih =>
    have ht : ((stabilize ρ x s cap).getD []).length ≤ cap * (1 + 2*Fintype.card X ^ 2) := by
      cases he : stabilize ρ x s cap with
      | none => exact Nat.zero_le _
      | some t => exact output_le ρ x s hs he
    rw [fixManyCost,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * fixReserve _ _ _ _)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (work_le ρ x s hc hs))
      (Nat.mul_le_mul_right _ ht)) (ih _ (D.reduce_bound _))

end GI.Quartic
