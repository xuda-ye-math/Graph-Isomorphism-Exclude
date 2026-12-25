module

public import Isomorphism.LogSquared.QuotientRAM.Matrix

@[expose] public section

/-! # The paired lift gives the literal direct-product projection -/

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

open GI.RAM.First.Affine.Chart.Seed

namespace Piece

variable {c} (P : Piece c)

/-- The first lift is in the common seed factor. Move the result back
to the indicated direct factor of the original quotient. -/
def rootLift (g : P.group) (j : P.Index) : P.group :=
  P.job.seed.copies.recover P.job.permutation g j

def select (g : P.group) (j : P.Index) : P.group := P.job.move (P.pos j) (P.rootLift g j)

abbrev system := P.job.seed.bundle

def projectionAt (j : P.Index) : P.sectionImage →* P.sectionImage :=
  (P.system.inc j).comp ((Pi.evalMonoidHom (fun _ => P.job.seed.T) j).comp
    P.system.read.toMonoidHom)

theorem projected (g : P.group) (j : P.Index) :
    P.projection (P.select g j) = P.projectionAt j (P.projection g) := by
  let x := P.job
  let w := x.seed
  change x.project (x.move (w.pos j) (w.copies.recover x.permutation g j)) =
    x.shift (w.pos j) (w.bundle.read (x.project g) j).val
  rw [x.move_project]
  exact congrArg (x.shift (w.pos j)) (w.copies.recovered x.permutation x.faithful x.onto g j)

theorem lands (j : P.Index) :
    (P.projectionAt j).range = P.image (P.block j) := by
  let w := P.job.seed
  have onto : Function.Surjective ((Pi.evalMonoidHom (fun _ => w.T) j).comp
      w.bundle.read.toMonoidHom) := by
    intro t
    refine ⟨w.bundle.pack (fun _ => t),?_⟩
    change w.bundle.read (w.bundle.pack (fun _ => t)) j = t
    rw [w.bundle.read_pack]
  have eq := P.component_eq (P.pos j)
  change ((w.bundle.inc j).comp ((Pi.evalMonoidHom (fun _ => w.T) j).comp w.bundle.read.toMonoidHom)).range = _
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr onto,Subgroup.map_top]
  exact (w.range j).trans eq.symm

theorem single (j k : P.Index) (g : P.sectionImage) :
    P.system.read (P.projectionAt j g) k =
      if k = j then P.system.read g j else 1 := by
  change P.system.read (P.system.inc j (P.system.read g j)) k = _
  rw [P.system.read_inc]
  by_cases h : k = j
  · rw [h,Pi.mulSingle_eq_same,ite_eq_left rfl]
  rw [Pi.mulSingle_eq_of_ne h,ite_eq_right h]

end Piece

end GI.LogSquared.QuotientChief
end
