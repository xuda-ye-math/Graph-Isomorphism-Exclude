module

public import GITheory.Position.Batches.Positions
public import GITheory.Table.Roster

@[expose] public section

/-!
# Batch rows use only the position image

The position image acts directly by permuting subsets. Since every image
element comes from the actual group, invariant lists of rows and their
computed orbit lists remain invariant. Both levels of row permutations
are obtained by pulling back this action.
-/

namespace GI.Position.Batches

open Tables

variable {L G X : Type} {H : Type*} [Group L] [Group G] [Group H]

def positionImage (w : H →* Wreath G X) (η : L →* H) : L →* Equiv.Perm X :=
  (Wreath.projection G X).comp (w.comp η)

def onImage (w : H →* Wreath G X) (η : L →* H) :
    RightAction (positionImage w η).range (Finset X) where
  act I g := I.map (g.val⁻¹).toEmbedding
  act_one I := by
    ext i
    simp
    rfl
  act_mul I g h := by
    ext i
    simp only [Subgroup.coe_mul,mul_inv_rev,Finset.map_map,Finset.mem_map,
      Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply]

section Restrict

variable {Y Z : Type} [Group Y] [DecidableEq Z] {ρ : RightAction L Z}
  (p : Roster ρ) (π : L →* Y) (hs : Function.Surjective π)
  (σ : RightAction Y Z) (he : ∀ i g, σ.act i (π g) = ρ.act i g)

include hs he in
def projectRows : Roster σ where
  points := p.points
  distinct := p.distinct
  closed i hi h := by
    obtain ⟨g,rfl⟩ := hs h
    rw [he]
    exact p.closed _ hi g

theorem projectRows_act (i : p.Index) (g : L) :
    (projectRows p π hs σ he).action.act i (π g) = p.action.act i g := by
  apply p.injective
  exact ((projectRows p π hs σ he).equivariant i (π g)).trans
    ((he _ g).trans (p.equivariant i g).symm)

end Restrict

variable {w : H →* Wreath G X} {η : L →* H} [DecidableEq X]
  (p : Roster ((subsets w).comap η))

def positionRows : Roster (onImage w η) :=
  projectRows p (positionImage w η).rangeRestrict (positionImage w η).rangeRestrict_surjective
    _ (fun _ _ => rfl)

theorem positionRows_act (i : p.Index) (g : L) :
    (positionRows p).action.act i ((positionImage w η).rangeRestrict g) = p.action.act i g :=
  projectRows_act p _ _ _ _ i g

def positionOrbit (q : Roster p.action) : Roster (positionRows p).action :=
  projectRows q (positionImage w η).rangeRestrict (positionImage w η).rangeRestrict_surjective
    _ (positionRows_act p)

theorem positionOrbit_act (q : Roster p.action) (i : q.Index) (g : L) :
    (positionOrbit p q).action.act i ((positionImage w η).rangeRestrict g) = q.action.act i g :=
  projectRows_act q _ _ _ _ i g

omit [DecidableEq X] in
theorem batch_bound [Fintype X] : p.points.length ≤ 2 ^ Fintype.card X :=
  p.distinct.length_le_card.trans_eq Fintype.card_finset

end GI.Position.Batches
