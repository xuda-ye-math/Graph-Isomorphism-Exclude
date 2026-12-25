module

public import Isomorphism.LogSquared.PerfectRAM.Traversal

@[expose] public section

/-! # Recognizing a moved position by equality of the reached images -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


namespace OrbitRows
variable {G X : Type} [Group G] {ρ : RightAction G X}
    (p : GI.Tables.Roster ρ) (l : List G) (x : X) (hl : p.points = l.map (ρ.act x))

include hl

theorem length : p.points.length = l.length := by rw [hl,List.length_map]

def rep (a : p.Index) : G := l.get (a.cast (length p l x hl))

theorem row (a : p.Index) : p.atRow a = ρ.act x (rep p l x hl a) := by
  have he := List.getElem_of_eq hl a.isLt
  rw [List.getElem_map] at he
  exact he

variable [DecidableEq X]

theorem hits (a b : p.Index) (g : G) :
    ρ.act x (rep p l x hl b) = ρ.act x (rep p l x hl a * g⁻¹) ↔
      b = p.action.toPerm g a := by
  rw [ρ.act_mul,← row p l x hl,← row p l x hl,← p.equivariant,RightAction.toPerm_apply]
  exact p.injective.eq_iff

end OrbitRows

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
