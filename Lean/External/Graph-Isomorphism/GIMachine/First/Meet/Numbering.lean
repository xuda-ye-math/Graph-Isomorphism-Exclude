module

public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# The numbering used by a single-block intersection

The extra factor has degree zero. The one block point is numbered
zero and fixed. The p original labels occupy positions 1 through p.
These statements hold for every element of the returned wreath group.
-/

namespace GI.RAM.First.Meet

open GI.Faithful GI.Tables

variable {G : Type} [Group G] {d p n : ℕ}

structure Extends (σ : Perm p) (τ : Perm n) : Prop where
  degree : n = p+1
  first : ∀ i : Fin n, i.val = 0 → (τ i).val = 0
  rest : ∀ (i : Fin n) (j : Fin p), i.val = j.val+1 → (τ i).val = (σ j).val+1

abbrev Source (d : ℕ) (G : Type) [Group G] := Wreath (G × (noExtra d).group) (Fin 1)

abbrev padded (R : Numbered d p G) :=
  Wreath.numbered 1 (addAuxiliary R (noExtra d)).action

def project (d : ℕ) (G : Type) [Group G] : Source d G →* G :=
  (Pair.base G).comp (Wreath.map (Fin 1) (MonoidHom.fst _ _))

theorem projection (z : Source d G) : project d G z = (z.base 0).1 := rfl

private theorem aux_apply (R : Numbered d p G) (g : G × (noExtra d).group) (x : Fin p) :
    (addAuxiliary R (noExtra d)).action g x = R.action g.1 x := by
  change (finSumFinEquiv (m := p) (n := 0)).permCongr
    (Equiv.Perm.sumCongr (R.action g.1) g.2.val) (Fin.castAdd 0 x) = _
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem origin :
    ((Wreath.blockNumbering 1 p) (.inl 0)).val = 0 := rfl

private theorem offset (x : Fin p) :
    ((Wreath.blockNumbering 1 p) (.inr (0,x))).val = x.val + 1 := by
  change 1 + (x.val + p * 0) = _
  omega

private theorem first_apply (R : Numbered d p G) (z : Source d G) :
    padded R z ((Wreath.blockNumbering 1 p) (.inl 0)) =
      (Wreath.blockNumbering 1 p) (.inl 0) := by
  change (Wreath.blockNumbering 1 p).permCongr
    (Wreath.faithful (Fin 1) (addAuxiliary R (noExtra d)).action z) _ = _
  erw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact congrArg (Wreath.blockNumbering 1 p)
    (congrArg Sum.inl (Subsingleton.elim (z.outer 0) 0))

private theorem rest_apply (R : Numbered d p G) (z : Source d G) (x : Fin p) :
    padded R z ((Wreath.blockNumbering 1 p) (.inr (0,x))) =
      (Wreath.blockNumbering 1 p) (.inr (0,R.action (project d G z) x)) := by
  change (Wreath.blockNumbering 1 p).permCongr
    (Wreath.faithful (Fin 1) (addAuxiliary R (noExtra d)).action z) _ = _
  erw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  apply congrArg (Wreath.blockNumbering 1 p)
  change Sum.inr ((Wreath.action (Fin 1)
    (RightAction.ofPerm (addAuxiliary R (noExtra d)).action)).toPerm z (0,x)) = _
  rw [RightAction.toPerm_apply]
  apply congrArg Sum.inr
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · change (RightAction.ofPerm (addAuxiliary R (noExtra d)).action).act x
      (z⁻¹.base 0) = R.action (project d G z) x
    erw [Wreath.inv_base, Subsingleton.elim (z.outer 0) 0,
      RightAction.ofPerm_act, map_inv, inv_inv, aux_apply]
    rfl

theorem extends_padded (R : Numbered d p G) (z : Source d G) :
    Extends (R.action (project d G z)) (padded R z) := by
  refine ⟨by change 1 + 1*p = p+1; omega,?_,?_⟩
  · intro i hi
    rw [show i = Wreath.blockNumbering 1 p (.inl 0) from Fin.ext (hi.trans origin.symm),
      first_apply,origin]
  · intro i x hi
    rw [show i = Wreath.blockNumbering 1 p (.inr (0,x)) from Fin.ext (hi.trans (offset x).symm),
      rest_apply,offset]

end GI.RAM.First.Meet
