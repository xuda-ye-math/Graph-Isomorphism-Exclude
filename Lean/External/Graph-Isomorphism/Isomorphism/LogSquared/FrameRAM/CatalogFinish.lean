module

public import Isomorphism.LogSquared.FrameRAM.CatalogPass

@[expose] public section

/-! # Repeated full passes leave a solvable local intersection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Subgroup
namespace LocalSylow
variable {G : Type} [Group G]


namespace Catalog
open scoped _root_.Classical
open GI.Supplement
variable (C : Catalog G) (s : List G) 

def repeatPass (n k : ℕ) := (fun r => C.pass r n)^[k] s

variable [Finite G] (n : ℕ)

theorem below (k : ℕ) : listGroup (C.repeatPass s n k) ≤ listGroup s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [repeatPass,Function.iterate_succ_apply']
    exact (C.pass_le _ _).trans ih

theorem keeps (k : ℕ) :
    listGroup (C.repeatPass s n k) ⊔ C.K = listGroup s ⊔ C.K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatPass,Function.iterate_succ_apply']
    exact (C.pass_join _ _).trans ih

theorem solves (hd : Nat.card G ∣ n.factorial) (k : ℕ)
    (small : Nat.card (listGroup s) < 2^(k+1)) :
    Group.IsSolvable (C.K ⊓ listGroup (C.repeatPass s n k) : Subgroup G) := by
  induction k generalizing s with
  | zero =>
    have h : listGroup s = ⊥ := by
      by_contra hne
      have a := subgroup_doubles (bot_lt_iff_ne_bot.mpr hne)
      rw [card_bot,mul_one] at a
      exact small.not_ge a
    change Group.IsSolvable (C.K ⊓ listGroup s : Subgroup G)
    rw [h,inf_bot_eq]
    infer_instance
  | succ k ih =>
    rcases (C.pass_le s n).eq_or_lt with he | hlt
    · have _ := C.fixed s hd he
      have _ : Group.IsNilpotent (C.K ⊓ listGroup s : Subgroup G) :=
        Group.nilpotent_of_mulEquiv
          (((C.K.subgroupOf (listGroup s)).equivMapOfInjective (listGroup s).subtype
            (listGroup s).subtype_injective).trans
            (MulEquiv.subgroupCongr (subgroupOf_map_subtype _ _)))
      exact Group.isSolvable_of_isSolvable_injective
        (inclusion_injective (inf_le_inf_left C.K (C.below s n (k+1))))
    rw [repeatPass,Function.iterate_succ_apply]
    rw [pow_succ'] at small
    exact ih _ (Nat.lt_of_mul_lt_mul_left ((subgroup_doubles hlt).trans_lt small))

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
