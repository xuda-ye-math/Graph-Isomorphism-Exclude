module

public import GIReduce.LogSquared.Positions.TreeResidualReply

@[expose] public section

/-!
# Choose the supplement by bounded Sylow normalizer descent on the label domain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open Subgroup
variable {G X I : Type} [Group G] [Fintype I] [Fintype X] (A : Named G I) (t : ℕ)
    (D : Service.Domain G X) [DecidableEq (Subgroup G)] (pick : GI.Supplement.Chooser (A.core t))

def descend (_D : Service.Domain G X) : Subgroup G := GI.Supplement.run (A.core t) pick (Fintype.card X) (2^(Fintype.card X^2))

theorem descend_spec :
    let J := descend A t pick D
    A.core t ⊔ J = ⊤ ∧ Group.IsNilpotent (A.core t ⊓ J : Subgroup G) ∧ Strict A t J := by
  let _ := Finite.of_injective _ D.faithful
  have hd := card_dvd_of_injective D.ρ.toPerm D.faithful
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := X)] at hd
  have ho := card_le_degree_pow _ D.faithful
  rw [Nat.card_eq_fintype_card (α := X),← pow_two] at ho
  obtain ⟨he,hn⟩ := GI.Supplement.run_spec (A.core t) pick (Fintype.card X) hd _ ho
  exact ⟨(sup_comm _ _).trans he,hn,strict_of_nilpotent A t _ hn⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

