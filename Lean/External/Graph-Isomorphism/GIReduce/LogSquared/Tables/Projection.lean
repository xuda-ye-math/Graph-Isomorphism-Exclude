module

public import GIReduce.LogSquared.Tables.Bundle

@[expose] public section

/-!
# Equivariant projections between orbit lists

A surjection of keys together with inclusion of the corresponding
subgroups induces a surjection of orbit lists. Keeping the same
subgroup also keeps the underlying set of rows.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Bundle
variable [DecidableEq X] [DecidableEq Y] (P : Bundle ρ X) (Q : Bundle ρ Y)

def blocks := (P.action.prod ρ).onBlocks _ P.invariant

def tableAction : RightAction G P.Index where
  act i g := P.number (P.blocks.act (P.number.symm i) g)
  act_one i := by rw [P.blocks.act_one,P.number.apply_symm_apply]
  act_mul i g h := by rw [P.number.symm_apply_apply,P.blocks.act_mul]

theorem move (i : X) (x : Fin n) (g : G) :
    P.tableAction.act (P.cell i x) g = P.cell (P.action.act i g) (ρ.act x g) := by
  change P.number (P.blocks.act (P.number.symm (P.cell i x)) g) = _
  rw [cell,P.number.symm_apply_apply]
  rfl

theorem fixes (J : Subgroup G) (ha : J ≤ P.action.toPerm.ker)
    (hr : J ≤ ρ.toPerm.ker) : J ≤ P.tableAction.toPerm.ker := by
  intro g hg
  apply (P.tableAction.ker_iff_fixed g).mpr
  intro a
  obtain ⟨i,x,rfl⟩ := P.represent a
  rw [P.move,(P.action.ker_iff_fixed g).mp (ha hg),(ρ.ker_iff_fixed g).mp (hr hg)]

def rows (a : P.Index) : Set (Fin n) := {x | ∃ i, P.cell i x = a}

theorem rows_cell (i : X) (x y : Fin n) :
    y ∈ P.rows (P.cell i x) ↔ ∃ g ∈ P.part i, ρ.act x g = y := by
  constructor
  · rintro ⟨j,h⟩
    exact ((P.cell_eq i j x y).mp h.symm).2
  exact fun h => ⟨i,((P.cell_eq i i x y).mpr ⟨rfl,h⟩).symm⟩

structure Link where
  key : X → Y
  onto : Function.Surjective key
  respects : ∀ i g, key (P.action.act i g) = Q.action.act (key i) g
  inside : ∀ i, P.part i ≤ Q.part (key i)

namespace Link
variable {P Q} (u : Link P Q)

def project : Quotient P.rel → Quotient Q.rel :=
  Quotient.map (fun t => (u.key t.1,t.2)) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,g,hg,he⟩
    exact ⟨congrArg u.key h,g,u.inside i hg,he⟩)

def up (a : P.Index) : Q.Index := Q.number (u.project (P.number.symm a))

theorem at_cell (i : X) (x : Fin n) : u.up (P.cell i x) = Q.cell (u.key i) x := by
  rw [up,cell,P.number.symm_apply_apply]
  rfl

def layer : Layer P.tableAction Q.tableAction where
  parent := u.up
  covers := by
    intro a
    obtain ⟨j,x,rfl⟩ := Q.represent a
    obtain ⟨i,rfl⟩ := u.onto j
    exact ⟨_,u.at_cell i x⟩
  respects := by
    intro a g
    obtain ⟨i,x,rfl⟩ := P.represent a
    rw [P.move,u.at_cell,u.at_cell,Q.move,u.respects]

theorem rows_same (h : ∀ i, P.part i = Q.part (u.key i)) (a : P.Index) :
    Q.rows (u.layer.parent a) = P.rows a := by
  obtain ⟨i,x,rfl⟩ := P.represent a
  ext y
  change y ∈ Q.rows (u.up (P.cell i x)) ↔ _
  rw [u.at_cell,Q.rows_cell,P.rows_cell,h]

theorem cover : FiberCover P.rows Q.rows u.layer := by
  intro a x
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := u.onto j
    exact ⟨P.cell i x,u.at_cell i x,i,rfl⟩
  rintro ⟨b,rfl,i,h⟩
  subst b
  exact ⟨u.key i,(u.at_cell i x).symm⟩

end Link
end Bundle
end GI.LogSquared.Star
