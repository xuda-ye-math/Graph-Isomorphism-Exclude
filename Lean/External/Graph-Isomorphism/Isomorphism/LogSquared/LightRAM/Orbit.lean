module

public import Isomorphism.LogSquared.LightRAM.Forward
public import Isomorphism.LogSquared.LightRAM.Pointwise
public import Isomorphism.LogSquared.CoordinateRAM.PointElimInverse

@[expose] public section

/-! # The cyclic rows computed over the splitting field and stored over its prime field -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace Job

variable (t : Job)

abbrev baseModule : Module (ZMod t.B.p) t.N.V := Module.compHom _ (algebraMap _ t.B.F)
attribute [local instance] baseModule

abbrev baseTower : IsScalarTower (ZMod t.B.p) t.B.F t.N.V :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] baseTower

abbrev native := Coordinates.fromBasis (tower t.B.e t.N.b)
abbrev rows (l : List t.N.V) := Elimination.rows t.native.tests l

theorem vector_eq (v : t.N.V) : t.vector v = Elimination.row t.native.tests v :=
  native_row t.B.e t.N.b v

end Job

attribute [local instance] Job.baseModule Job.baseTower

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem operators (gs : ∀ i, List (x i).N.A.ambient)
    (hg : PermList Γ (fun i => (gs i).map (x i).amb)) :
    BlockRun.Operators (fun i => (x i).native.tests) gs
      (fun i g v => (x i).N.D.action.act g v) Γ := by
  refine ⟨Atom.Probe.count (l := gs) (f := fun i => (x i).amb) hg,?_⟩
  intro β Δ e inc j hj v hv
  have w := Atom.Probe.get (l := fun i => gs (e i)) (f := fun i => (x (e i)).amb)
    (hg.weaken inc) (h.total.weaken inc) (i := j) hj
  have z := h.pull (Δ := Δ) e inc.port inc.value
  exact (z.move (fun i => (gs (e i)).get (j i)) w v
    (hv.congr fun i => ((x (e i)).vector_eq _).symm)).congr
      fun i => (x (e i)).vector_eq _

theorem cyclic (I : ∀ i, Finset (x i).N.X)
    (u : Shown Γ (fun i => board (x i).x) I)
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).rows ((x i).N.R.cyclic (I i) (x i).N.D (x i).N.b (v i))) :=
  BlockRun.orbit (fun i => (x i).N.b) (fun i => (x i).N.D) _ h.field h.data.n
    (h.operators _ (h.independent I u)) v (hv.congr fun i => (x i).vector_eq _)

theorem transported (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (l : ∀ i, List (x i).N.V) (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows ((l i).map ((x i).N.D.action.act (g i)).symm.toLinearMap)) :=
  BlockRun.backward (fun i => (x i).N.b) h.field h.data.n
    (fun i => (x i).N.D.action.act (g i)) (h.forward g hg) l hl

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
