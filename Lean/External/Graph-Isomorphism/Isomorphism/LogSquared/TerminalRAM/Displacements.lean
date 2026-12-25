module

public import Isomorphism.LogSquared.TerminalRAM.Frame
public import GIMachine.Quartic.Elimination.Project
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-! # Translating one vector-pair problem to a solvable affine problem -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {e : ℕ}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

variable {x : α → Scene e}

open GI.RAM.Quartic.Elimination

namespace Scene

variable (x : Scene e)

abbrev delta (g : x.N.G) := x.N.action.act g x.pair.source - x.pair.source
abbrev goal (w : x.N.G) := x.N.action.act w⁻¹ x.pair.target - x.pair.source
abbrev row (v : x.N.V) := Elimination.row x.N.coords.tests v
abbrev rows (v : List x.N.V) := Elimination.rows x.N.coords.tests v

end Scene

namespace Input

variable (h : Input Γ x)

include h

theorem act (g : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => cover (x i).N (g i)))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).N.action.act (g i) (v i))) := by
  have hw := Split.Presentation.width h.core.data
  exact Operators.eval (p := fun i => (x i).y.prime)
    (V := fun i => (x i).N.V) (W := fun i => (x i).N.V)
    (fun i => (x i).N.coords) (fun i => (x i).N.coords.tests)
    (fun i => (x i).N.action.act (g i)) v h.core.data.prime hw hw
    (Split.Presentation.basis h.core.data) (Split.Presentation.matrix h.core.data g hg) hv

theorem subtract (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (v i - (x i).pair.source)) :=
  sub_row (V := fun i => (x i).N.V) (ds := fun i => (x i).N.coords.tests)
    (x := v) (y := fun i => (x i).pair.source) h.core.data.prime hv h.core.data.source

theorem displacement (g : ∀ i, (x i).N.G)
    (hg : Scan.Table Γ (fun i => cover (x i).N (g i))) :
    Word Γ (fun i => (x i).row ((x i).delta (g i))) :=
  h.subtract (fun i => (x i).N.action.act (g i) (x i).pair.source)
    (h.act g hg (fun i => (x i).pair.source) h.core.data.source)

theorem goal (w : ∀ i, (x i).N.G) (hw : Scan.Table Γ (fun i => cover (x i).N (w i))) :
    Word Γ (fun i => (x i).row ((x i).goal (w i))) := by
  have inv : Scan.Table Γ (fun i => cover (x i).N (w i)⁻¹) := by
    apply Word.congr (hw.inv h.core.data.degree)
    intro i
    dsimp only
    rw [map_inv]
  exact h.subtract (fun i => (x i).N.action.act (w i)⁻¹ (x i).pair.target)
    (h.act (fun i => (w i)⁻¹) inv (fun i => (x i).pair.target) h.core.data.target)

theorem deltas : Word Γ (fun i => (x i).rows ((x i).S.gens.map (x i).delta)) := by
  let l := fun i => (x i).S.gens
  let f := fun i g => cover (x i).N g
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := f) h.lifts
  have ht := Atom.Probe.entries (l := l) (f := f) h.lifts h.core.data.degree
  exact map_rows (p := fun i => (x i).y.prime) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).N.coords.tests) (fun i => (x i).delta) hn
    ((h.liftFin n).displacement (fun z => (l z.1).get z.2) ht)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
