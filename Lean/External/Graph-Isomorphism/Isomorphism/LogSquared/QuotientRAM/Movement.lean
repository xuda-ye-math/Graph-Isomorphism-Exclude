module

public import Isomorphism.LogSquared.QuotientRAM.Components
public import GIMachine.First.Direct.Coordinate.Index

@[expose] public section

/-! # Conjugation on the computed factor lists -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.Tables.Fixed GI.RAM.First.Direct.Coordinate

namespace Motion

variable {H : Type} [Group H] {d s : ℕ} {x : Joint.Section d s H}
    (w : x.Seed)

abbrev label (j : w.Index) := w.moved (w.pos j)

theorem equivariant (j : w.Index) (g : H) :
    label w (index w j g) = x.shifts.act (label w j) g := by
  rw [label,located]
  exact x.shifts.act_mul _ _ _

def movement : RightAction H w.Index where
  act j g := index w j g
  act_one j := w.unique ((equivariant w j 1).trans (x.shifts.act_one _))
  act_mul j g h := by
    apply w.unique
    change label w _ = label w _
    rw [equivariant,equivariant,equivariant,x.shifts.act_mul]

end Motion

namespace Piece

variable {c} (P : Piece c)

abbrev Index := Fin P.representatives.length
abbrev pos (j : P.Index) : c.group := P.representatives.get j
abbrev block (j : P.Index) := P.row P.seedList (P.pos j)

def movement : RightAction c.group P.Index := Motion.movement P.job.seed

theorem moved (g : c.group) (i : P.Index) :
    P.component P.seedList (P.pos (P.movement.act i g)) =
      P.component P.seedList (P.pos i * g) := by
  rw [P.component_eq,P.component_eq]
  exact located P.job.seed i g

theorem compose (s : List P.group) (u g : c.group) :
    P.row (P.row s u) g = P.row s (u * g) := by
  rw [row,row,row,List.map_map,mul_inv_rev,map_mul]
  rfl

theorem sends (g : c.group) (i : P.Index) :
    listGroup (P.row (P.block i) g) = listGroup (P.block (P.movement.act i g)) := by
  rw [block,block,P.compose,P.lifted,P.lifted]
  exact congrArg (fun K : Subgroup P.sectionImage => K.comap P.projection)
    (show P.job.seed.moved (P.pos i * g) = P.job.seed.moved (P.pos (P.movement.act i g)) from
      (located P.job.seed i g).symm)

end Piece

end GI.LogSquared.QuotientChief
end
