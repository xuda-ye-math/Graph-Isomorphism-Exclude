module

public import GIReduce.LogSquared.Positions.TreePassiveKernel

@[expose] public section

/-!
# Turn a passive-kernel join into one restricted comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

structure Request where
  group : Subgroup G
  gap : Gap (A.onGroup group.subtype) (N.subgroupOf group) t

variable [N.Normal] {X : Type} [Fintype X] (D : Service.Domain G X)
    [DecidableEq (Subgroup G)] (pick : GI.Supplement.Chooser (join A N t))

def select : {j : Request A N t // join A N t ⊔ j.group = ⊤} := by
  let _ := Finite.of_injective _ D.faithful
  have hd := card_dvd_of_injective D.ρ.toPerm D.faithful
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := X)] at hd
  have ho := card_le_degree_pow _ D.faithful
  rw [Nat.card_eq_fintype_card (α := X),← pow_two] at ho
  let J := GI.Supplement.run (join A N t) pick (Fintype.card X) (2^(Fintype.card X^2))
  obtain ⟨he,hn⟩ := GI.Supplement.run_spec (join A N t) pick (Fintype.card X) hd _ ho
  exact ⟨⟨J,gap_on A N t J hn⟩,(sup_comm _ _).trans he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

