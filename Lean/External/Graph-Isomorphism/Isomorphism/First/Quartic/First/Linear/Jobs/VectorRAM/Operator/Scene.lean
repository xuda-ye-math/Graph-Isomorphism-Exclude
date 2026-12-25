module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Regular
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Evaluate
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Operator

@[expose] public section

/-!
# The regular representation kernel probe

Both the initial radical and a large-index cyclic subgroup use the
same equation. The solver acts on a faithful subgroup of the original
permutation cover. Its linear module is the full operator algebra,
with the original unthinned spanning rows.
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

structure Scene where
  q : Jobs.Transport.Query
  ordered : q.N.points.Nodup
  G : Type
  [grp : Group G]
  [eq : DecidableEq G]
  into : G →* q.N.G
  faithful : Function.Injective into
  s : List G
  full : listGroup s = ⊤
  soluble : Group.IsSolvable
    (GI.Abelian.Types.Regular.lifted (q.N.action.comap into)).left.range

attribute [instance] Scene.grp Scene.eq

namespace Scene

variable (x : Scene)

abbrev ρ := x.q.N.action.comap x.into
abbrev act := (cover x.q.N).comp x.into
abbrev basis := x.ρ.opCoordinates x.s x.q.N.coords x.full
abbrev lift := GI.Abelian.Types.Regular.lifted x.ρ

theorem pullback (g : x.G) :
    (x.q.N.π.comap x.into).toPerm g = x.q.N.π.toPerm (x.into g) := by
  ext a
  simp only [RightAction.toPerm_apply,RightAction.comap_act,map_inv]

def frame : Dispatch.Frame x.q.p x.q.P where
  G := x.G
  V := x.ρ.operators
  finite := GI.Abelian.Types.Regular.finite_operators _
  π := x.q.N.π.comap x.into
  faithful := fun _ _ he => x.faithful (x.q.N.faithful (by rwa [x.pullback,x.pullback] at he))
  points := x.q.N.points
  full := x.q.N.full
  gens := x.s
  generated := x.full
  action := x.lift
  coords := x.basis
  solvable := x.soluble

def equation : Dispatch.Affine x.frame where
  f g := x.lift.act g 1 - (1 : x.ρ.operators)
  cocycle g r := by
    change x.lift.act (g*r) 1 - 1 = x.lift.act r (x.lift.act g 1 - 1) +
      (x.lift.act r 1 - 1)
    erw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := 0

def parent : Solvable.Frame where
  p := x.q.p
  P := x.q.P
  N := x.frame
  n := x.q.n
  e := x.q.N.number
  order := (Regular.Layers.Affine.Build.view x.q.N x.ordered).points

theorem act_eq : x.parent.act = x.act := by
  ext g : 1
  exact congrArg x.q.N.number.permCongrHom (x.pullback g)

def job : Solvable.Job := ⟨x.parent,x.equation⟩

abbrev result := (x.equation.solve (Dispatch.effective x.q.p x.q.P)).answer
abbrev kernel := Solvable.generators x.result

end Scene

structure Input (Γ : Context α) (x : α → Scene) : Prop where
  data : Jobs.Transport.Data Γ (fun i => (x i).q)
  gens : PermList Γ (fun i => (x i).s.map (x i).act)

end RegularKernel

end GI.Quartic.Large.Linear.Jobs.VectorRAM

