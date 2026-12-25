module

public import GIReduce.Vector.Affine.Induced.Route
public import GIReduce.Bound.Ordinary.Elementary.Reply
public import GITheory.Table.Closure

@[expose] public section

/-!
# One compatible table after composing all principal restrictions

The row representatives of the composite subgroup determine a unique
local element for every transition. Routing three transitions around
a rectangle proves compatibility of the vector table. Its simultaneous
matches are exactly the original vector transporter.
-/

namespace GI.Vector.Affine.Frame.Restriction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Restriction)

theorem outer_iff (i j : C.Row) (g : N.G) :
    C.outer.act i g = j ↔ C.rep i * g * (C.rep j)⁻¹ ∈ C.embed.range := by
  rw [← C.name_eq,C.rep_eq]
  change C.number ((GI.Position.Batches.cosets C.embed.range).act (C.number.symm i) g) = j ↔ _
  rw [← Equiv.eq_symm_apply,← C.rep_eq,name,name,RightAction.act_mul]

def enter (i j : C.Row) (g : C.child.G) : N.G := (C.rep i)⁻¹ * C.embed g * C.rep j

theorem enter_eq (i j : C.Row) (g : C.child.G) :
    C.rep i * C.enter i j g * (C.rep j)⁻¹ = C.embed g := by
  rw [enter,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]

theorem enter_moves (i j : C.Row) (g : C.child.G) : C.outer.act i (C.enter i j g) = j :=
  (C.outer_iff _ _ _).mpr ⟨g,(C.enter_eq i j g).symm⟩

theorem route_enter (i j : C.Row) (g : C.child.G) : C.route i (C.enter i j g) = g := by
  apply C.faithful
  rw [C.route_eq,C.enter_moves,C.enter_eq]

theorem enter_route {i j : C.Row} {g : N.G} (h : C.outer.act i g = j) :
    C.enter i j (C.route i g) = g := by
  rw [enter,C.route_eq,h,mul_assoc,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]

theorem route_back (i : C.Row) (g : N.G) :
    C.route (C.outer.act i g) g⁻¹ = (C.route i g)⁻¹ := by
  exact (inv_eq_of_mul_eq_one_right (by rw [← C.route_mul,mul_inv_cancel,C.route_one])).symm

variable (v u : N.V)

def vectorTable : Table N.G C.Row :=
  fun i j => {g | C.outer.act i g = j ∧
    C.child.action.act (C.route i g) (C.row v i) = C.row u j}

theorem vector_compatible : Compatible C.outer (C.vectorTable v u) where
  moves _ _ _ h := h.1
  ternary := by
    intro i i' j j' g h k hg hh hk
    have he : C.route i (g * h⁻¹ * k) =
        C.route i g * (C.route i' h)⁻¹ * C.route i' k := by
      rw [C.route_mul,C.route_mul,C.outer.act_mul,hg.1,← hh.1,C.outer.act_inv,C.route_back]
    refine ⟨C.outer.act_ternary hg.1 hh.1 hk.1,?_⟩
    rw [he]
    exact C.child.action.vectors.act_ternary hg.2 hh.2 hk.2

theorem vector_matches (hs : N.action.Simple) :
    Matches C.outer (C.vectorTable v u) = {g | N.action.act g v = u} := by
  ext g
  change _ ↔ N.action.act g v = u
  rw [← C.compare hs]
  exact ⟨fun h i => (h i).2,fun h i => ⟨rfl,h i⟩⟩

end GI.Vector.Affine.Frame.Restriction
