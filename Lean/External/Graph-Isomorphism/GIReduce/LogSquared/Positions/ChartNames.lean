module

public import GIReduce.LogSquared.Positions.ChartExact

@[expose] public section

/-!
# Fixing every heavy name costs at most the original position mass
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

def naming := (Main D).comap η

theorem named (g : naming D η) (i : Heavy A w u) :
    ((η.comp (naming D η).subtype) g).val.outer i.val = i.val :=
  Subgroup.mem_iInf.mp (show η g.val ∈ Main D from g.property) i

def onNames : RightAction S (Heavy A w u → X) where
  act v g i := (η g).val.outer⁻¹ (v i)
  act_one v := by rw [map_one]; rfl
  act_mul v g h := by rw [map_mul]; rfl

theorem naming_eq :
    naming D η = (onNames D η).stabilizer (fun i => i.val) := by
  ext g
  rw [RightAction.mem_stabilizer,show g ∈ naming D η ↔ η g ∈ Main D from Iff.rfl,
    Main,Subgroup.mem_iInf]
  constructor
  · intro hg
    exact funext fun i => Equiv.Perm.inv_eq_iff_eq.mpr (Eq.symm (hg i))
  intro hg i
  exact (Equiv.Perm.inv_eq_iff_eq.mp (congrFun hg i)).symm

theorem name_bound (hu : Fintype.card X ≤ u) :
    (naming D η).index ≤ 2^(LinearLayout.mass A w) := by
  rw [naming_eq]
  refine (GI.Selection.index_stabilizer _ _).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_fun]
  have hm := hu.trans ((Nat.le_add_right u 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  refine (Nat.pow_le_pow_left hm _).trans ?_
  rw [← pow_mul,mul_comm,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Nat.pow_le_pow_right (by decide) (Finset.sum_le_sum_of_injOn
    (fun i : Heavy A w u => i.val) Subtype.val_injective.injOn (Finset.subset_univ _)
    (fun i _ => i.property) (fun _ _ _ => Nat.zero_le _))

end Chart

end Mixed
end GI.LogSquared.Positions
end

