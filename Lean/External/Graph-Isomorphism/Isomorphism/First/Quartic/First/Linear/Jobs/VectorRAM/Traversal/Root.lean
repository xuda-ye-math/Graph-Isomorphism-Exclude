module

public import GIReduce.Bound.Enumeration.Ordinary.Source.Weight
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Tree
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Operator.Scene
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Direct
public import GIMachine.Quartic.Affine.Descent.View

@[expose] public section

/-!
# A single ambient dialogue for all affine subproblems

The root stores the actual projected replies and the script for
issuing each request. The validity proof applies only below the
advertised request-size bound. Every stage supplies that bound for
all the requests it makes.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

abbrev Command (q : Jobs.Transport.Query) (n : ℕ) (r : Rates) :=
  Terminal.Call q.d r n q.N.G (q.d + q.n)

structure Root where
  q : Jobs.Transport.Query
  hd : 5 ≤ q.d
  n : ℕ
  bounded : q.N.Bounds n
  sourced : GI.Vector.Source.Sourced q.N.action n
  ordered : q.N.points.Nodup
  r : Rates
  w : Monomial
  c : Monomial
  denominator : Descent.Denominator q.N q.A.denote
  simple : Descent.Enumeration.Simple q.N q.A.denote n r w c
  respond : ∀ z : Command q n r, z.val.Reply
  issue : Command q n r → Script
  correct : ∀ z, z.val.measure (Relative.presentation q.N) ≤
    r.localPrice.bits.eval (Scales.mk q.d).P n →
    Projected q.n q.A.denote z.val (respond z)

namespace Root

variable (a : Root)

abbrev Frame := GI.Vector.Affine.Frame.{0,0} a.q.p a.q.P a.q.d
abbrev Dialog (X : Type) := Terminal.Dialogue a.q.d a.r a.n a.q.N.G (a.q.d + a.q.n) X
abbrev Sub (M : a.Frame) := Subframe a.q.N a.q.A.denote M

variable {X Y : Type}

def log (f : a.Dialog X) := (f.requests a.respond).flatMap a.issue

theorem valid {p : X → Prop} {w c : ℕ}
    (s : Stage a.q.d a.n a.r (Relative.presentation a.q.N) a.q.A.denote p w c) :
    p (s.body.run a.respond) :=
  s.valid a.respond fun z hz => a.correct z ((s.priced a.respond).2.2 z hz)

theorem log_bind (f : a.Dialog X) (g : X → a.Dialog Y) :
    a.log (f.bind g) = a.log f ++ a.log (g (f.run a.respond)) := by
  rw [log,Query.requests_bind,List.flatMap_append]
  rfl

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
  Descent.Enumeration.build a.hd a.denominator a.simple b.i b.x b.bounds b.positive b.silent

abbrev result := b.process.body.run a.respond
abbrev log := a.log b.process.body
abbrev input := GI.RAM.First.Quartic.Inflation.Affine.packet b.act b.x
abbrev output := GI.RAM.First.Quartic.Inflation.Solvable.reply b.act b.result.data

theorem exact_result : b.x.Exact b.result := a.valid b.process

end Node

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal
