module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Traversal.Enter
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Replaying affine descent with a simple-stage solver

The size of the ambient instance, the maximum degree and the root
packet suffice as inputs. Neither the tree of cuts nor the branch
indices form part of the input.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : α → Root}

theorem run (s : Screens Γ a) (degree : Num Γ (fun i => (a i).q.d))
    (size : Num Γ (fun i => (a i).n)) {b : ∀ i, Node (a i)}
    (word : Word Γ (fun i => (b i).input)) :
    Plays Γ (fun i => (b i).log) (fun i => (b i).output) := by
  have cap : Num Γ (fun i => (a i).cap) :=
    ((Cap.fixed_power size 12).add degree).add (Num.const Γ 2)
  have reserve : Num Γ (fun i => (a i).reserve) :=
    ((Num.const Γ 8).mul (Cap.fixed_power cap 16)).add (Num.const Γ 8)
  exact Tape.tree (p := fun i => (a i).ports) (d := fun i => (b i).M.dimension)
    (enter s) (resume Γ a) reserve (Cap.fixed_power size 6)
    (fun i => (b i).bounds.dimension) word (fun i => (b i).visit)

namespace Root

variable (a : Root)

theorem fixed : a.q.A.denote.ker ≤ a.q.N.action.left.ker :=
  a.q.A.joint_kernel.le.trans inf_le_right

abbrev embedding := Subframe.root a.q.N a.q.A.denote a.fixed

def first (y : a.q.N.VectorPair) : Node a where
  M := a.q.N
  i := a.embedding
  same := rfl
  x := Descent.equation y
  bounds := a.bounded
  sourced := a.sourced
  positive := y.positive
  silent := Descent.equation_silent a.embedding y

abbrev solve (y : a.q.N.VectorPair) :=
  Descent.Enumeration.solve a.hd a.bounded a.fixed a.denominator.gens a.denominator.generated
    a.denominator.short a.simple y

theorem log_eq (y : a.q.N.VectorPair) : a.log (a.solve y).body = (a.first y).log :=
  a.log_map (a.first y).process.body GI.Vector.Affine.Frame.Clipped.data

theorem output_eq (y : a.q.N.VectorPair) :
    Solvable.reply (cover a.q.N) ((a.solve y).body.run a.respond) = (a.first y).output := by
  change Solvable.reply (cover a.q.N) (((a.first y).process.body.bind
    fun v => .done v.data).run a.respond) = _
  erw [Query.run_bind]
  rfl

end Root

theorem solve (s : Screens Γ a) (degree : Num Γ (fun i => (a i).q.d))
    (size : Num Γ (fun i => (a i).n)) {y : ∀ i, (a i).q.N.VectorPair}
    (word : Word Γ (fun i => Affine.packet (cover (a i).q.N) (Descent.equation (y i)))) :
    Plays Γ (fun i => (a i).log ((a i).solve (y i)).body)
      (fun i => Solvable.reply (cover (a i).q.N) (((a i).solve (y i)).body.run (a i).respond)) :=
  (run s degree size (b := fun i => (a i).first (y i)) word).congr
    (fun i => ((a i).log_eq (y i)).symm) (fun i => ((a i).output_eq (y i)).symm)

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal
