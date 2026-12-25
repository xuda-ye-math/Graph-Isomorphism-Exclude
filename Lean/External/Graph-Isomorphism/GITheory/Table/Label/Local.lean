module

public import GITheory.Table.Label.Tuple
public import GITheory.Table.Label.Pull

@[expose] public section

/-!
# Bounding the local action by restrictions

The local permutation image is determined by the action on one
parent fiber. Any finite code that distinguishes these restrictions
therefore bounds the image order.
-/

namespace GI.Tables.Layer

variable {H : Type} [Group H] {n m : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (j : Fin m)

theorem same_local (g h : σ.stabilizer j) :
    (p.children j).action.toPerm g = (p.children j).action.toPerm h ↔
      ∀ x, p.parent x = j → ρ.act x g.val = ρ.act x h.val := by
  rw [← inv_inj,Equiv.Perm.ext_iff]
  simp only [RightAction.inv_toPerm_apply]
  constructor
  · intro he x hx
    obtain ⟨i,rfl⟩ := p.child_index j hx
    exact (((p.children j).equivariant i g).symm.trans
      (congrArg (p.children j).atRow (he i))).trans ((p.children j).equivariant i h)
  · intro he i
    apply (p.children j).injective
    rw [(p.children j).equivariant,(p.children j).equivariant]
    exact he _ (p.parent_at j i)

theorem order_by {Y : Type} [Finite Y] (f : σ.stabilizer j → Y)
    (hf : ∀ g h, f g = f h → ∀ x, p.parent x = j → ρ.act x g.val = ρ.act x h.val) :
    Nat.card (p.children j).action.toPerm.range ≤ Nat.card Y := by
  let π := (p.children j).action.toPerm
  let r := Function.surjInv π.rangeRestrict_surjective
  have hr (z : π.range) : π (r z) = z.val :=
    congrArg Subtype.val (Function.surjInv_eq π.rangeRestrict_surjective z)
  apply Nat.card_le_card_of_injective (f ∘ r)
  intro z w he
  apply Subtype.ext
  rw [← hr,← hr]
  exact (p.same_local j _ _).mpr (hf _ _ he)

theorem fiber_length :
    (p.children j).points.length = (Finset.univ.filter (fun x => p.parent x = j)).card := by
  rw [← List.toFinset_card_of_nodup (p.children j).distinct]
  apply congrArg Finset.card
  ext x
  simp only [List.mem_toFinset,p.mem_children,Finset.mem_filter,Finset.mem_univ,true_and]

end GI.Tables.Layer
