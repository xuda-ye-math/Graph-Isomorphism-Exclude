module

public import Isomorphism.LogSquared.PayloadRAM.Channels
public import GIReduce.Bound.LogSquared.TerminalEntry.Solve
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Tree
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Operator.Scene
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Direct
public import GIMachine.Quartic.Affine.Descent.View

@[expose] public section

/-!
# A single ambient dialogue for all affine subproblems

Every affine node uses the same short-answer stream and the same
numbering of the underlying permutation cover. The charged query
at a node determines both its actual reply and its ordered log.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Payload (Host)

structure Root where
  e : ℕ
  h : Host e
  job : VectorEntry.Child h.x.F e
  n : ℕ
  hdn : h.x.d ≤ n
  bounded : job.frame.Bounds n
  sourced : GI.Vector.Source.Sourced job.frame.action n
  ordered : job.frame.points.Nodup
  work : ℕ
  calls : ℕ
  denominator : Descent.Denominator job.frame job.problem.denote
  simple : TerminalEntry.SimpleAt h.x.F h.c h.w h.u n work calls job.frame job.problem.denote

namespace Root
variable (a : Root)

abbrev q := VectorEntry.Carrier.pairQuery a.job
abbrev hd : 5 ≤ a.q.d := a.h.x.hd
abbrev Frame := GI.Vector.Affine.Frame.{0,0} a.q.p a.q.P a.q.d
abbrev Dialog (X : Type) := a.h.port.Program X
abbrev Sub (M : a.Frame) := Subframe a.q.N a.q.A.denote M
abbrev respond := a.h.f

variable {X Y : Type}
abbrev log (f : a.Dialog X) := a.h.port.log f

theorem valid {p : X → Prop} {w c : ℕ}
    (s : TerminalEntry.Stage a.h.x.F a.h.c a.h.w a.h.u p w c) :
    p (s.body.run a.respond) := s.valid _ (a.h.checks _)

theorem log_bind (f : a.Dialog X) (g : X → a.Dialog Y) :
    a.log (f.bind g) = a.log f ++ a.log (g (f.run a.respond)) := a.h.port.log_bind _ _

theorem log_map (f : a.Dialog X) (g : X → Y) :
    a.log (f.bind fun y => .done (g y)) = a.log f := by
  rw [a.log_bind]
  exact List.append_nil _

end Root

variable {a : Root}

structure Node (a : Root) where
  M : a.Frame
  i : a.Sub M
  same : M.points = a.q.N.points
  x : GI.Vector.Affine.Job M
  bounds : M.Bounds a.n
  sourced : GI.Vector.Source.Sourced M.action a.n
  positive : 0 < M.dimension
  silent : i.Silent x

namespace Node

variable (b : Node a)

abbrev act := (cover a.q.N).comp b.i.into

def view : GI.RAM.First.Quartic.Inflation.Affine.Descent.View b.M b.act where
  e := a.q.N.number
  points := by
    rw [b.same]
    exact (GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build.view a.q.N a.ordered).points
  action g y := by
    change a.q.N.number (b.M.π.act y g⁻¹) =
      a.q.N.number (a.q.N.π.act (a.q.N.number.symm (a.q.N.number y)) (b.i.into g)⁻¹)
    rw [Equiv.symm_apply_apply,← map_inv,b.i.reads]

abbrev process :=
  TerminalEntry.descend a.denominator a.simple a.hdn b.i b.x b.bounds b.sourced b.positive b.silent

abbrev result := b.process.body.run a.respond
abbrev log := a.log b.process.body
abbrev input := GI.RAM.First.Quartic.Inflation.Affine.packet b.act b.x
abbrev output := GI.RAM.First.Quartic.Inflation.Solvable.reply b.act b.result.data

theorem exact_result : b.x.Exact b.result := a.valid b.process

end Node

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end
