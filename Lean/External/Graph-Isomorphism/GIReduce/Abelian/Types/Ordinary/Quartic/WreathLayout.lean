module

public import GIReduce.Abelian.Types.MaskTransport
public import GITheory.Bound.Intersection.WreathGenerators

@[expose] public section

/-!
# Slot owners for a numbered wreath action

Every block label and all points of that block have one owner.
The extra top domain is the only part without a row label.
-/

namespace GI.Wreath

open GI.Abelian.Types

variable {q n m : ℕ}

def rowOwner (q n : ℕ) (x : Fin (q + q*n)) : Fin q :=
  match (blockNumbering q n).symm x with
  | .inl i => i
  | .inr z => z.1

theorem rowOwner_marker (i : Fin q) :
    rowOwner q n (blockNumbering q n (.inl i)) = i := by
  rw [rowOwner,Equiv.symm_apply_apply]

theorem rowOwner_local (i : Fin q) (x : Fin n) :
    rowOwner q n (blockNumbering q n (.inr (i,x))) = i := by
  rw [rowOwner,Equiv.symm_apply_apply]

abbrev rows (q n : ℕ) := numbered q (MonoidHom.id (Equiv.Perm (Fin n)))

theorem rowOwner_move (b : Wreath (Equiv.Perm (Fin n)) (Fin q)) (x : Fin (q + q*n)) :
    rowOwner q n (rows q n b x) = b.outer (rowOwner q n x) := by
  obtain ⟨a,rfl⟩ := (blockNumbering q n).surjective x
  change rowOwner q n ((blockNumbering q n).permCongr
    (faithful _ (MonoidHom.id _) b) (blockNumbering q n a)) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i =>
    change rowOwner q n (blockNumbering q n (.inl (b.outer i))) = _
    rw [rowOwner_marker,rowOwner_marker]
  | inr z =>
    obtain ⟨i,y⟩ := z
    let A := action (Fin q) (RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin n))))
    change rowOwner q n (blockNumbering q n (.inr (A.toPerm b (i,y)))) = _
    rw [RightAction.toPerm_apply,rowOwner_local]
    change b⁻¹.outer⁻¹ i = _
    rw [rowOwner_local,inv_outer,inv_inv]

theorem rowOwner_fixed (b : Wreath (Equiv.Perm (Fin n)) (Fin q)) (i : Fin q)
    (h : ∀ x, rowOwner q n x = i → rows q n b x = x) : b.base i = 1 := by
  apply inv_injective
  apply Equiv.ext
  intro y
  let e := blockNumbering q n
  have he := h (e (.inr (i,y))) (rowOwner_local i y)
  have hv : (rows q n b)⁻¹ (e (.inr (i,y))) = e (.inr (i,y)) :=
    (rows q n b).symm_apply_eq.mpr he.symm
  rw [← map_inv] at hv
  change e.permCongr (faithful _ (MonoidHom.id _) b⁻¹) (e (.inr (i,y))) = _ at hv
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply] at hv
  let A := action (Fin q) (RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin n))))
  have ht : A.toPerm b⁻¹ (i,y) = (i,y) := Sum.inr.inj (e.injective hv)
  rw [RightAction.toPerm_apply,inv_inv] at ht
  exact congrArg Prod.snd ht

def chartOwner (m q n : ℕ) (y : Fin (m + (q + q*n))) : Option (Fin q) :=
  match finSumFinEquiv.symm y with
  | .inl (_ : Fin m) => none
  | .inr x => some (rowOwner q n x)

def combined (a : Equiv.Perm (Fin m)) (b : Wreath (Equiv.Perm (Fin n)) (Fin q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr a (rows q n b))

theorem chartOwner_move (a : Equiv.Perm (Fin m)) (b : Wreath (Equiv.Perm (Fin n)) (Fin q))
    (y : Fin (m + (q + q*n))) :
    chartOwner m q n (combined a b y) = withEmpty b.outer (chartOwner m q n y) := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective y
  rw [combined,Equiv.permCongr_apply,Equiv.symm_apply_apply,chartOwner,Equiv.symm_apply_apply,
    chartOwner,Equiv.symm_apply_apply]
  cases x with
  | inl => rfl
  | inr z => exact congrArg some (rowOwner_move b z)

theorem chartOwner_fixed (a : Equiv.Perm (Fin m)) (b : Wreath (Equiv.Perm (Fin n)) (Fin q))
    (i : Fin q) (h : ∀ y, chartOwner m q n y = some i → combined a b y = y) :
    b.base i = 1 := by
  apply rowOwner_fixed
  intro x hx
  have he := h (finSumFinEquiv (.inr x)) (by rw [chartOwner,Equiv.symm_apply_apply]; exact congrArg some hx)
  rw [combined,Equiv.permCongr_apply,Equiv.symm_apply_apply] at he
  exact Sum.inr.inj (finSumFinEquiv.injective he)

end GI.Wreath
