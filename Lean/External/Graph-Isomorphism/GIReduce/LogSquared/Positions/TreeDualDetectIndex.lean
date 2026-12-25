module

public import GIReduce.LogSquared.Positions.TreeDualDetectAxes

@[expose] public section

/-! # Obtaining exactly one coordinate per distinct accepted subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

variable {I : Type} {E : Subgroup G} [E.Normal] {A : I → Subgroup G}

abbrev Accepted (b : ℕ) (G : Type) [Group G] := {x : G // Large b (twice x)}

namespace Components
variable [Finite G] (c : Components b E A)

def index (x : Accepted b G) : I := (c.hit x.val x.property).choose

theorem index_spec (x : Accepted b G) : twice x.val = A (c.index x) :=
  (c.hit x.val x.property).choose_spec

theorem onto : Surjective c.index := by
  intro i
  obtain ⟨x,e⟩ := c.found i
  let y : Accepted b G := ⟨x,by rw [e]; exact c.size i⟩
  exact ⟨y,c.distinct ((c.index_spec y).symm.trans e)⟩

theorem same (x y : Accepted b G) :
    c.index x = c.index y ↔ twice x.val = twice y.val := by
  rw [c.index_spec,c.index_spec,c.distinct.eq_iff]

end Components

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
