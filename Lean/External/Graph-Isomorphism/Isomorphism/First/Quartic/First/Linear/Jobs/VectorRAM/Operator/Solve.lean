module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Operator.Data
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-!
# Computing the kernel of the restricted module action

The identity operator is sent to the matrix of a generator. Thus the
offset of this equation is the difference of two explicitly available
rows. The zero target forces the element to act as the identity.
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

theorem one : Word Γ (fun i => Elimination.row (x i).basis.tests 1) :=
  Operators.identity (p := fun i => (x i).q.p) (G := fun i => (x i).G)
    (V := fun i => (x i).q.N.V) (fun i => (x i).ρ) (fun i => (x i).q.N.coords)
    (Split.Presentation.width h.data) (Split.Presentation.basis h.data)

theorem offset (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Word Γ (fun i => Elimination.row (x i).basis.tests
      ((x i).lift.act (g i) 1 - (1 : (x i).ρ.operators))) := by
  have hw := Operators.pack (p := fun i => (x i).q.p) (G := fun i => (x i).G)
    (V := fun i => (x i).q.N.V) (fun i => (x i).ρ) (fun i => (x i).q.N.coords)
    (fun i => (x i).ρ.element (g i)) (Split.Presentation.width h.data) (h.matrix g hg)
  have ha : Word Γ (fun i => Elimination.row (x i).basis.tests ((x i).lift.act (g i) 1)) := by
    apply hw.congr
    intro i
    apply congrArg (Elimination.row (x i).basis.tests)
    exact (mul_one _).symm
  exact sub_row (V := fun i => (x i).ρ.operators) (ds := fun i => (x i).basis.tests)
    (x := fun i => (x i).lift.act (g i) 1) (y := fun _ => 1) h.data.prime ha h.one

set_option maxHeartbeats 600000 in
theorem job : Solvable.Input Γ (fun i => (x i).job) := by
  refine ⟨h.frame,?_,?_⟩
  · exact map_rows (p := fun i => (x i).q.p) (V := fun i => (x i).ρ.operators)
      (l := fun i => (x i).s) (cs := fun i => (x i).basis.tests)
      (fun i g => (x i).lift.act g 1 - (1 : (x i).ρ.operators)) h.count
      ((h.liftFin (fun i => (x i).s.length)).offset (fun z => (x z.1).s.get z.2) h.entries)
  · exact zero_row (p := fun i => (x i).q.p) (V := fun i => (x i).ρ.operators)
      (fun i => (x i).basis.tests) h.width

theorem solve : PermList Γ (fun i => (x i).kernel.map (x i).act) := by
  have a := Solvable.solver h.job
  have b := (Solvable.parts (G := fun i => (x i).G) (n := fun i => (x i).q.n)
    (fun i => (x i).parent.act) (fun i => (x i).result) h.data.degree a).1
  apply Word.congr b
  intro i
  dsimp only
  rw [(x i).act_eq]
  rfl

end Input

end RegularKernel

end GI.Quartic.Large.Linear.Jobs.VectorRAM

