module

public import GITheory.LogSquared.Positions.Reciprocal

@[expose] public section

/-!
# Commutation on the witness frame including a central kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Movement
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G)

theorem commute {l y : G} (hy : y ∈ Y)
    (hl : l ∈ pointwise ρ (differences ρ Y))
    (hf : l ∈ pointwise (dual ρ) (fixed ρ Y).dualAnnihilator) (x : V) :
    ρ.act (y*l) x = ρ.act (l*y) x := by
  have he := hl _ (difference ρ Y hy x)
  have hm : ρ.act l x - x ∈ fixed ρ Y := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := fixed ρ Y)]
    exact (Submodule.mem_dualCoannihilator _).mpr fun f h => (dual_iff ρ l f).mp (hf f h) x
  have hv := hm y hy
  rw [map_sub] at he hv
  rw [ρ.act_mul,ρ.act_mul,sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hv]
  abel

end Movement

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def Central : Prop := ∀ g : G, (∀ i v, (A.action i).act g v = v) → g ∈ Subgroup.center G

variable [Fintype I] (Y : Subgroup G)

theorem commute_local {l y : G} (hy : y ∈ Y) (hl : l ∈ A.row (A.witness Y))
    (i : I) (v : A.V i) :
    (A.action i).act (y*l) v = (A.action i).act (l*y) v := by
  rw [row,Subgroup.mem_iInf] at hl
  have h := hl i
  simp only [Subgroup.mem_inf,primal,dual,witness,Marks.basis_space] at h
  exact Movement.commute _ _ hy h.1 h.2 v

open scoped commutatorElement
open Subgroup

theorem central_bracket (hc : A.Central) :
    ⁅Y,A.row (A.witness Y)⁆ ≤ center G := by
  apply commutator_le.mpr
  intro y hy l hl
  apply hc
  intro i v
  rw [commutatorElement_def,mul_assoc (y*l),← mul_inv_rev,
    LinearRight.act_mul,A.commute_local Y hy hl,← LinearRight.act_mul,
    mul_inv_cancel,LinearRight.act_one]

theorem commutes [Group.IsPerfect Y] (hc : A.Central) :
    ∀ y ∈ Y, ∀ l ∈ A.row (A.witness Y), Commute y l := by
  have h := (A.central_bracket Y hc).trans (center_le_centralizer Y)
  have he : ⁅Y,A.row (A.witness Y)⁆ = ⊥ := by
    conv_lhs => lhs; rw [← commutator_eq_self (H := Y)]
    apply commutator_commutator_eq_bot_of_rotate
    · exact commutator_eq_bot_iff_le_centralizer.mpr h
    rw [commutator_comm (A.row _)]
    exact commutator_eq_bot_iff_le_centralizer.mpr h
  exact fun y hy l hl => (commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅y,l⁆ ∈ (⊥ : Subgroup G) from he ▸ commutator_mem_commutator hy hl))

end Named

end GI.LogSquared.Positions
end

