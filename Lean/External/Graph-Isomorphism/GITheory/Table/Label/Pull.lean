module

public import GITheory.Table.Label.Representation
public import Mathlib.GroupTheory.Perm.Finite

@[expose] public section

/-!
# Using a representation through a group homomorphism

Pulling an action back along a homomorphism can only shrink each local
permutation image. If the action was faithful, the new kernel is exactly
the homomorphism kernel. The points and their cluster assignments do
not change.
-/

namespace GI.Tables

variable {H P : Type} [Group H] [Group P] {n m : ℕ}
    {ρ : RightAction P (Fin n)} {σ : RightAction P (Fin m)}

namespace Layer

variable (p : Layer ρ σ) (π : H →* P)

def comap : Layer (ρ.comap π) (σ.comap π) where
  parent := p.parent
  covers := p.covers
  respects x g := p.respects x (π g)

theorem local_range (j : Fin m) :
    ((p.comap π).children j).action.toPerm.range ≤ (p.children j).action.toPerm.range := by
  rintro _ ⟨g,rfl⟩
  let g' : σ.stabilizer j := ⟨π g.val,g.property⟩
  refine ⟨g',?_⟩
  apply Equiv.ext
  intro i
  change (p.children j).action.act i g'⁻¹ = ((p.comap π).children j).action.act i g⁻¹
  apply (p.children j).injective
  rw [(p.children j).equivariant,RightAction.comap_act]
  change _ = ((p.comap π).children j).atRow (((p.comap π).children j).action.act i g⁻¹)
  refine Eq.trans ?_ (((p.comap π).children j).equivariant i g⁻¹).symm
  exact congrArg (ρ.act ((p.children j).atRow i)) (map_inv π g.val).symm

theorem local_order (j : Fin m) :
    Nat.card ((p.comap π).children j).action.toPerm.range ≤
      Nat.card (p.children j).action.toPerm.range :=
  Nat.card_le_card_of_injective (Subgroup.inclusion (p.local_range π j))
    (Subgroup.inclusion_injective _)

end Layer

namespace Label.Representation

variable (z : Representation P) (π : H →* P)

theorem kernel : (z.action.comap π).toPerm.ker = π.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  have he : (z.action.comap π).toPerm g = z.action.toPerm (π g) := by
    apply Equiv.ext
    intro x
    rw [RightAction.toPerm_apply,RightAction.toPerm_apply,RightAction.comap_act,map_inv]
  rw [he,← map_one z.action.toPerm,z.faithful.eq_iff]

end Label.Representation

end GI.Tables
