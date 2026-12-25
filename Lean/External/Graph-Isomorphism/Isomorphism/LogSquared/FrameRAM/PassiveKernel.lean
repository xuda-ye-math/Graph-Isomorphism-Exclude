module

public import Isomorphism.LogSquared.FrameRAM.SupportRequest

@[expose] public section

/-! # Compute passive kernels by point tests in the current subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable (v : Node) (J : Subgroup v.H) (ys : List v.Y) (s : List J)

abbrev fixes (j : Fin ys.length) :=
  (perm (v.v.q.incl.comp J.subtype)).stabilizer (ys.get j)

theorem point_cap (full : ∀ y, y ∈ ys) (j : Fin ys.length) :
    (v.fixes J ys j).index ≤ ys.length := by
  have _ := Finite.of_injective _ (v.repr_inj J)
  apply (GI.Selection.index_stabilizer _ _).trans
  rw [Nat.card_eq_fintype_card,← Fintype.card_fin ys.length]
  exact Fintype.card_le_of_surjective ys.get (fun y => List.mem_iff_get.mp (full y))

def silentRows := SmallMeet.chain (v.fixes J ys) s ys.length ys.length

theorem silent_eq (full : ∀ y, y ∈ ys) (hs : listGroup s = ⊤) :
    listGroup (v.silentRows J ys s) = (v.projection J).ker := by
  have _ := Finite.of_injective _ (v.repr_inj J)
  ext g
  rw [silentRows,SmallMeet.all _ _ _ (v.point_cap J ys full),hs,projection,
    RightAction.ker_iff_fixed]
  simp only [Subgroup.mem_top,true_and,fixes,RightAction.mem_stabilizer]
  constructor
  · intro h y
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (full y)
    exact h j
  exact fun h j => h (ys.get j)

structure PointsRead (Γ : Formula.Context α) (a : α → Node) (ys : ∀ i, List (a i).Y) : Prop where
  full : ∀ i y, y ∈ ys i
  count : Num Γ (fun i => (ys i).length)
  tests : SmallMeet.Indexed (fun i => (a i).act)
    (fun i j => (perm (a i).v.q.incl).stabilizer ((ys i).get j)) Γ

end Node

end GI.LogSquared.FrameRAM
end
