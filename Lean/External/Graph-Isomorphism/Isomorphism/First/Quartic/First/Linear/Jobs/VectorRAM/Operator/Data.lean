module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Operator.Scene

@[expose] public section

/-!
# Evaluating the operator module on the given cover

The displayed list supplies the subgroup generators in exactly the
order used to form the operator coordinates. The action on all their
products is evaluated by ordinary matrix multiplication.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace RegularKernel

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {α β : Type} {Γ : Context α}

namespace Input

variable {x : α → Scene} (h : Input Γ x)

include h

theorem liftFin (k : α → ℕ) : Input (Γ.bindFin k) (fun z => x z.1) :=
  ⟨Jobs.Transport.Data.of_word (h.data.word.liftFin k), Word.liftFin h.gens k⟩

theorem count : Num Γ (fun i => (x i).s.length) :=
  Atom.Probe.count (l := fun i => (x i).s) (f := fun i g => (x i).act g) h.gens

theorem entries :
    Scan.Table (Γ.bindFin fun i => (x i).s.length)
      (fun z => (x z.1).act ((x z.1).s.get z.2)) :=
  Atom.Probe.entries (l := fun i => (x i).s) (f := fun i g => (x i).act g)
    h.gens h.data.degree

theorem matrix (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Word Γ (fun i => Elimination.rows (x i).q.N.coords.tests
      ((x i).q.N.coords.gens.map ((x i).ρ.act (g i)))) :=
  Split.Presentation.matrix h.data (fun i => (x i).into (g i)) hg

theorem width : Num Γ (fun i => (x i).basis.tests.length) :=
  Operators.width (p := fun i => (x i).q.p) (G := fun i => (x i).G)
    (V := fun i => (x i).q.N.V) (fun i => (x i).ρ) (fun i => (x i).q.N.coords)
    (Split.Presentation.width h.data) (Split.Presentation.basis h.data)

set_option maxHeartbeats 650000 in
theorem basis : Word Γ (fun i => Elimination.rows (x i).basis.tests (x i).basis.gens) :=
  Operators.generators (p := fun i => (x i).q.p) (G := fun i => (x i).G)
    (V := fun i => (x i).q.N.V) (fun i => (x i).ρ) (fun i => (x i).q.N.coords)
    h.data.prime (Split.Presentation.width h.data) (Split.Presentation.basis h.data)
    (fun i => (x i).s) h.count ((h.liftFin (fun i => (x i).s.length)).matrix (fun z => (x z.1).s.get z.2) h.entries)
    (fun i => (x i).full)

set_option maxHeartbeats 650000 in
theorem action (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Word Γ (fun i => Elimination.rows (x i).basis.tests
      ((x i).basis.gens.map ((x i).lift.act (g i)))) := by
  have hp := Split.Probe.products (p := fun i => (x i).q.p) (G := fun i => (x i).G)
    (V := fun i => (x i).q.N.V) (fun i => (x i).ρ) (fun i => (x i).q.N.coords)
    h.data.prime (Split.Presentation.width h.data) (Split.Presentation.basis h.data)
    g (h.matrix g hg) (fun i => (x i).basis.gens) h.basis
  apply hp.congr
  intro i
  apply congrArg (Elimination.rows (x i).basis.tests)
  apply List.map_congr_left
  intro u _
  rfl

set_option maxHeartbeats 650000 in
theorem frame : Solvable.Data Γ (fun i => (x i).parent) := by
  refine ⟨h.data.prime,h.data.degree,h.width,?_,h.basis,?_⟩
  · apply Word.congr h.gens
    intro i
    dsimp only
    rw [(x i).act_eq]
    rfl
  · exact Affine.collect Codec.nat.list.list (fun i => (x i).s)
      (fun i g => ((x i).parent.images g).map (x i).parent.values)
      h.count ((h.liftFin (fun i => (x i).s.length)).action (fun z => (x z.1).s.get z.2) h.entries)

end Input

end RegularKernel

end GI.Quartic.Large.Linear.Jobs.VectorRAM

