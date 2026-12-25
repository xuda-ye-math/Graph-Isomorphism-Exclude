module

public import Isomorphism.LogSquared.FrameRAM.GradeInput

@[expose] public section

/-! # Build the row program with actual image intersections and explicit residual generators -/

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

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet
open GI.Service Blocks.Operators Blocks.Sections
attribute [local instance] subModule subTower residue_normal
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) {x : b.Mark} (t : b.group) (u : Numbering x)

attribute [local instance] finiteSpace
variable {p : b.node.Model} (R : Model.Room p)

theorem finiteImage (x : b.Mark) : Finite (image x) := by
  let _ := Finite.of_injective _ (atRow_inj x)
  exact Finite.of_surjective _ (onto x)

attribute [local instance] finiteImage

variable (x : b.Mark) (r : (numbering p x).Grades D w t)

abbrev factory := ((numbering p x).cover D w).build b.origin (w.destination t)
  (residue x) (numbering p x).domain (residualGens x) (residual_eq x)
  (initial D w x) (initial_top D w x) (bounds x) r
  (fun j => imageMeet x R (Tail.group j.coset).subtype (Tail.group j.coset).subtype_injective)

abbrev program := Blocks.Operators.program b.lifts (b.node.inside b.B) b.marks x b.outside
  b.outside_ker ((numbering p x).lifts D w).pick ((numbering p x).pick D w)
  b.node.Z b.origin w.success.inside t (factory D w t R x r)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
