module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTransversal

@[expose] public section

/-!
# Test only the table length and model scan, leaving the alternating split to the proof
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.Simple GI.RadicalFree Function
variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    {u : List T} (main : GI.CFSG) {b r : ℕ}

def screenModel (u : List T) (b r : ℕ) : Option (GI.LogSquared.Models.Answer u.length) :=
  if Nat.clog 2 u.length ≤ (b * Nat.clog 2 (r+2))^2 then none else GI.LogSquared.Models.scan u

def dropRate (b : ℕ) := b^2 + orderPower

omit [Group.IsPerfect T] [DecidableEq T] in
theorem cheap_price (hc : Cheap T) :
    Nat.clog 2 (Nat.card T) ≤ orderPower * Nat.clog 2 (minIndex T) := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm,pow_mul]
  exact (hc (embeds_minIndex T)).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

include main in
theorem drop_price (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T)
    (he : screenModel u b r = none) :
    Nat.clog 2 (Nat.card T) ≤ dropRate b * ((Nat.clog 2 (r+2))^2 + Nat.clog 2 (minIndex T))
      ∨ NaturalAlternating T := by
  unfold screenModel at he
  split at he
  · rename_i h
    rw [hun,mul_pow] at h
    exact Or.inl (h.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  rcases miss main hu hun he with hc | ha
  · exact Or.inl ((cheap_price hc).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.le_add_left _ _)))
  exact Or.inr ha

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem picked {a : GI.LogSquared.Models.Answer u.length} (he : screenModel u b r = some a) :
    (b * Nat.clog 2 (r+2))^2 < Nat.clog 2 u.length ∧ GI.LogSquared.Models.scan u = some a := by
  unfold screenModel at he
  split at he
  · contradiction
  exact ⟨by omega,he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

