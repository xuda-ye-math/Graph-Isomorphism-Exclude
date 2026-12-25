module

public import GIReduce.Abelian.Types.Ordinary.Quartic.WreathLayout

@[expose] public section

/-!
# Identity of a single numbered wreath row

Both the label and each local point of a row are fixed if its base
entry and the outer permutation are trivial. Points of the separate
top domain have no owner.
-/

namespace GI.Wreath

open GI.Abelian.Types

variable {q n m : ℕ}

theorem row_fixed_of_entry (b : Wreath (Equiv.Perm (Fin n)) (Fin q)) (ho : b.outer = 1)
    (x : Fin (q + q*n)) (hb : b.base (rowOwner q n x) = 1) : rows q n b x = x := by
  obtain ⟨a,rfl⟩ := (blockNumbering q n).surjective x
  change (blockNumbering q n).permCongr (faithful _ (MonoidHom.id _) b)
    (blockNumbering q n a) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i =>
    change blockNumbering q n (.inl (b.outer i)) = _
    rw [ho,Equiv.Perm.one_apply]
  | inr z =>
    obtain ⟨i,y⟩ := z
    rw [rowOwner_local] at hb
    let A := action (Fin q) (RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin n))))
    have he : A.act (i,y) b = (i,y) := by
      change (b.outer⁻¹ i,(b.base i)⁻¹ y) = (i,y)
      rw [ho,hb,inv_one,inv_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
    have hi : A.act (i,y) b⁻¹ = (i,y) := by
      simpa only [he] using A.act_inv (i,y) b
    change blockNumbering q n (.inr (A.toPerm b (i,y))) = _
    rw [RightAction.toPerm_apply,hi]

theorem chart_fixed_of_entry (a : Equiv.Perm (Fin m))
    (b : Wreath (Equiv.Perm (Fin n)) (Fin q)) (ha : a = 1) (ho : b.outer = 1)
    (y : Fin (m + (q + q*n)))
    (hb : ∀ i, chartOwner m q n y = some i → b.base i = 1) :
    combined a b y = y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective y
  rw [combined,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases x with
  | inl t => rw [ha]; rfl
  | inr z =>
    have he := hb (rowOwner q n z) (by rw [chartOwner,Equiv.symm_apply_apply])
    change finSumFinEquiv (.inr (rows q n b z)) = _
    rw [row_fixed_of_entry b ho z he]

end GI.Wreath
