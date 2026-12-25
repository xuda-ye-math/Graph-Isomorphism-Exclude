module

public import GIMachine.First.Wreath.Data

@[expose] public section

/-!
# Coordinates in the numbered wreath representation

The block points come first. A point inside a block uses the local
permutation of the destination block, since the numbered permutation
is the inverse of the right action on points.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful

variable {G : Type} [Group G] {d s q : ℕ}

abbrev Source (d q : ℕ) (G : Type) [Group G] := Wreath (G × (noExtra d).group) (Fin q)

abbrev forget (d q : ℕ) (G : Type) [Group G] : Source d q G →* Wreath G (Fin q) :=
  Wreath.map (Fin q) (MonoidHom.fst G (noExtra d).group)

abbrev includeBase (d q : ℕ) (G : Type) [Group G] : Wreath G (Fin q) →* Source d q G :=
  Wreath.map (Fin q) (MonoidHom.inl G (noExtra d).group)

abbrev number (R : Numbered d s G) (q : ℕ) := Wreath.numbered q R.action

abbrev enlarged (R : Numbered d s G) (q : ℕ) :=
  Wreath.numbered q (addAuxiliary R (noExtra d)).action

def top (s : ℕ) (i : Fin q) : Fin (q+q*s) := Wreath.blockNumbering q s (.inl i)

def point (i : Fin q) (j : Fin s) : Fin (q+q*s) := Wreath.blockNumbering q s (.inr (i,j))

@[simp] theorem top_val (i : Fin q) : (top s i).val = i.val := rfl

@[simp] theorem point_val (i : Fin q) (j : Fin s) :
    (point i j).val = q + (s*i.val + j.val) := by
  change q + (j.val + s*i.val) = _
  omega

theorem number_top (R : Numbered d s G) (z : Wreath G (Fin q)) (i : Fin q) :
    number R q z (top s i) = top s (z.outer i) := by
  change (Wreath.blockNumbering q s).permCongr (Wreath.faithful (Fin q) R.action z)
    (Wreath.blockNumbering q s (.inl i)) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem number_point (R : Numbered d s G) (z : Wreath G (Fin q)) (i : Fin q) (j : Fin s) :
    number R q z (point i j) = point (z.outer i) (R.action (z.base (z.outer i)) j) := by
  change (Wreath.blockNumbering q s).permCongr (Wreath.faithful (Fin q) R.action z)
    (Wreath.blockNumbering q s (.inr (i,j))) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  unfold point
  apply congrArg (Wreath.blockNumbering q s)
  change Sum.inr ((Wreath.action (Fin q) (RightAction.ofPerm R.action)).toPerm z (i,j)) = _
  rw [RightAction.toPerm_apply]
  change Sum.inr ((z⁻¹.outer)⁻¹ i,(RightAction.ofPerm R.action).act j (z⁻¹.base i)) = _
  rw [Wreath.inv_outer,inv_inv,Wreath.inv_base,RightAction.ofPerm_act,map_inv,inv_inv]

theorem auxiliary (R : Numbered d s G) :
    (addAuxiliary R (noExtra d)).action =
      R.action.comp (MonoidHom.fst G (noExtra d).group) := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro x
  change (finSumFinEquiv (m := s) (n := 0)).permCongr
    (Equiv.Perm.sumCongr (R.action g.1) g.2.val) (Fin.castAdd 0 x) = _
  erw [Equiv.permCongr_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem enlarged_eq (R : Numbered d s G) (z : Source d q G) :
    enlarged R q z = number R q (forget d q G z) := by
  unfold enlarged
  erw [auxiliary R]
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (Wreath.blockNumbering q s).surjective i
  cases x with
  | inl i =>
    let t : Numbered d s (G × (noExtra d).group) := addAuxiliary R (noExtra d)
    rw [← auxiliary R]
    exact (number_top t z i).trans (number_top R (forget d q G z) i).symm
  | inr y =>
    rcases y with ⟨i,j⟩
    change (Wreath.blockNumbering q s).permCongr (Wreath.faithful (Fin q)
      (R.action.comp (MonoidHom.fst G (noExtra d).group)) z)
        (Wreath.blockNumbering q s (.inr (i,j))) = _
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    change (Wreath.blockNumbering q s) (.inr
      ((Wreath.action (Fin q) (RightAction.ofPerm
        (R.action.comp (MonoidHom.fst G (noExtra d).group)))).toPerm z (i,j))) =
        number R q (forget d q G z) (point i j)
    rw [number_point,RightAction.toPerm_apply]
    change (Wreath.blockNumbering q s) (.inr
      ((z⁻¹.outer)⁻¹ i,(RightAction.ofPerm (R.action.comp
        (MonoidHom.fst G (noExtra d).group))).act j (z⁻¹.base i))) = _
    rw [Wreath.inv_outer,inv_inv,Wreath.inv_base,RightAction.ofPerm_act,map_inv,inv_inv]
    rfl

end GI.RAM.First.Blocks
