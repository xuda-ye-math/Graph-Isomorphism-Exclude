module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Input
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Root

@[expose] public section

/-!
# A local call of the installed simple solver

Such a call receives the original transport presentation, the ambient
lift list and the current affine packet. The current subgroup may be
strictly smaller than the original cover. Its permutations still use
the original point numbering.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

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

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

abbrev Settings (T : Schedule) := ∀ x : Scene T, Setup x

structure Case (A : Settings T) where
  x : Scene T
  ordered : x.N.points.Nodup
  b : Traversal.Node ((A x).root ordered)
  simple : b.M.action.Simple

variable {A : Settings T}

namespace Case

variable (y : Case A)

abbrev root := (A y.x).root y.ordered
abbrev stage := y.b.screen y.simple
abbrev log := y.root.log y.stage.body
abbrev answer := Solvable.reply y.b.act (y.stage.body.run y.root.respond)

end Case

structure Given (Γ : Context α) (y : α → Case A) : Prop where
  ambient : Input Γ (fun i => (y i).x)
  packet : Word Γ (fun i => (y i).b.input)
  size : Num Γ (fun i => (y i).x.size)

theorem Given.pull {y : α → Case A} (h : Given Γ y) {Δ : Context β}
    (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Given Δ (fun z => y (e z)) :=
  ⟨h.ambient.pull e r he,h.packet.pull e r he,h.size.pull e r he⟩

theorem Given.reindex {y : α → Case A} (h : Given Γ y) (f : β → α) :
    Given (Γ.reindex f) (fun i => y (f i)) :=
  h.pull f id (fun _ _ => rfl)

theorem Given.affine {y : α → Case A} (h : Given Γ y) :
    Affine.Data Γ (M := fun i => (y i).b.M)
      (fun i => (y i).b.act) (fun i => (y i).b.x) :=
  Affine.Data.read h.packet

def Executes (A : Settings T) : Prop :=
  ∀ {α : Type} {Γ : Context α} (y : α → Case A), Given Γ y →
    Layers.Plays Γ (fun i => (y i).log) (fun i => (y i).answer)

theorem screens (solve : Executes A) {x : α → Scene T}
    (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup)
    (size : Num Γ (fun i => (x i).size)) :
    Traversal.Screens Γ (fun i => (A (x i)).root (ordered i)) := by
  intro β Δ f inc b simple word
  exact solve (fun i => ⟨x (f i),ordered (f i),b i,simple i⟩)
    ⟨h.pull f inc.port inc.value,word,size.pull f inc.port inc.value⟩

theorem replay (solve : Executes A) {x : α → Scene T}
    (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup)
    (size : Num Γ (fun i => (x i).size)) :
    Layers.Plays Γ (fun i => (A (x i)).overflow.log) (fun i => (A (x i)).overflow.answer) := by
  have run := Traversal.solve (Γ := Γ) (a := fun i => (A (x i)).root (ordered i))
    (screens (A := A) solve h ordered size) h.core.degree size
    (y := fun i => (x i).pair) h.equation.write
  exact run.congr (fun i => ((A (x i)).log (ordered i)).symm)
    (fun i => ((A (x i)).answer (ordered i)).symm)

theorem overflow (solve : Executes (Scene.setup (main := main))) : Overflow main := by
  intro α Γ x h ordered _ _
  exact replay solve h ordered (h.size_of (OrbitSolver.domain (plan base 0)) (fun d =>
    uniform_domain (localPlan base 0 0 d) base 0 0))

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
