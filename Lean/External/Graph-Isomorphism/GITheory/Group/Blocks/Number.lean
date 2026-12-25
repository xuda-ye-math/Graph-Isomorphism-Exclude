module

public import GITheory.Group.Blocks.Forest

@[expose] public section

/-!
# Numbering computed blocks

The list of first-level classes supplies an explicit lookup in both
directions. Renaming the quotient action preserves the exact kernel.
-/

namespace GI.Service.Partition

variable {G X : Type} [Group G] {D : Domain G X} (P : Partition D)

def number : Quotient P.r ≃ Fin P.points.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (P.covers x)⟩
  invFun := P.points.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

def cell (x : X) := P.number (Quotient.mk P.r x)

theorem onto : Function.Surjective P.cell :=
  P.number.surjective.comp Quotient.mk_surjective

theorem cell_eq (x y : X) : P.cell x = P.cell y ↔ P.r x y :=
  P.number.injective.eq_iff.trans ⟨Quotient.exact,Quotient.sound⟩

def numbered : RightAction G (Fin P.points.length) where
  act i g := P.number (P.action.act (P.number.symm i) g)
  act_one i := by rw [P.action.act_one,P.number.apply_symm_apply]
  act_mul i g h := by rw [P.number.symm_apply_apply,P.action.act_mul]

theorem equivariant (x : X) (g : G) :
    P.cell (D.ρ.act x g) = P.numbered.act (P.cell x) g := by
  change P.number _ = P.number (P.action.act (P.number.symm (P.number _)) g)
  rw [P.number.symm_apply_apply]
  rfl

theorem numbered_kernel : P.numbered.toPerm.ker = P.K := by
  ext g
  rw [P.numbered.ker_iff_fixed,K,action,RightAction.block_kernel P.invariant]
  constructor
  · intro h x
    exact (P.cell_eq _ _).mp ((P.equivariant x g).trans (h _))
  intro h i
  obtain ⟨x,rfl⟩ := P.onto i
  exact (P.equivariant x g).symm.trans ((P.cell_eq _ _).mpr (h x))

variable [Fintype X]

theorem length_le : P.points.length ≤ Fintype.card X := by
  simpa using Fintype.card_le_of_surjective _ P.onto

theorem fiber_card (x : X) : Nat.card {y // P.cell y = P.cell x} = P.width x := by
  rw [width,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl X) (fun y => P.cell_eq y x))

end GI.Service.Partition
