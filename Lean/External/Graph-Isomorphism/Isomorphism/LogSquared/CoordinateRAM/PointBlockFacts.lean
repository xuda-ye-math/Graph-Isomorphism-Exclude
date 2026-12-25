module

public import Isomorphism.LogSquared.CoordinateRAM.PointFixedPort

@[expose] public section

/-! # The two positions and loop used by a nonletter product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

variable (v : Branch)
structure BlockFacts (g : v.z.R.here v.z.c v.z.main v.z.O) (c d : v.board.Cell) (P : Prop) where
  x : v.Block
  y : v.Block
  ex : v.z.origin (v.position c.1) = v.origin x
  ey : v.z.origin (v.position d.1) = v.origin y
  t : v.fixing (v.representative y)
  ht : t.val = v.D.transport x * g * (v.D.transport y)⁻¹
  k : Fin (v.rowsAt (v.representative y)).length
  l : Fin (v.rowsAt (v.representative y)).length
  hk : k.val = c.2.val
  hl : l.val = d.2.val
  check : P ↔ v.fixedTest (v.representative y) t k l

theorem facts (g : v.z.R.here v.z.c v.z.main v.z.O) (c d : v.board.Cell) (P : Prop)
    (w : v.rules g c d P) (hz : v.z.tag (v.position c.1) = 0) :
    Nonempty (v.BlockFacts g c d P) := by
  unfold rules productCase at w
  refine (w.2 hz).elim fun x hx => hx.elim fun y hy => ?_
  refine hy.2.2.elim fun t p => p.2.elim fun k q => q.elim fun l e => ?_
  with_reducible_and_instances
    exact ⟨⟨x,y,hy.1,hy.2.1,t,p.1,k,l,e.1,e.2.1,e.2.2⟩⟩

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
