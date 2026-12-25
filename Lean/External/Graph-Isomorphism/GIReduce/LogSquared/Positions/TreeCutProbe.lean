module

public import GIReduce.LogSquared.Positions.TreeCutTranslation

@[expose] public section

/-!
# Computing joint coordinate kernels without listing the product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

structure Probe (G : Type) [Group G] where
  Y : Type
  [fin : Fintype Y]
  [eq : DecidableEq Y]
  view : RightAction G Y
  cap : ℕ
  small : view.toPerm.ker.index ≤ cap

attribute [instance] Probe.fin Probe.eq

variable {G : Type} [Group G]

def joint : List (Probe G) → Subgroup G
  | [] => ⊤
  | u::l => u.view.toPerm.ker ⊓ joint l

def shrink (N : GI.Vector.Affine.Frame.{0,0} p P d) (u : Probe N.G)
    (A : Node N.G (Fintype.card P)) : Node N.G (Fintype.card P) where
  group := u.view.toPerm.ker ⊓ A.group
  normal := inferInstance
  gens := N.domain.reduce (N.π.kernelList u.view N.points Finset.univ.toList A.gens)
  generated := by
    rw [Domain.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ (by simp)
      (N.π.sum_base_of_faithful u.view N.points Finset.univ.toList N.full N.faithful _),
      A.generated,inf_comm]
  short := N.domain.reduce_bound _

def topNode (N : GI.Vector.Affine.Frame.{0,0} p P d) : Node N.G (Fintype.card P) where
  group := ⊤
  normal := inferInstance
  gens := N.domain.reduce N.gens
  generated := (N.domain.reduce_eq _).trans N.generated
  short := N.domain.reduce_bound _

def kernelNode (N : GI.Vector.Affine.Frame.{0,0} p P d) (u : Probe N.G) :=
  shrink N u (topNode N)

theorem kernel_group (u : Probe N.G) : (kernelNode N u).group = u.view.toPerm.ker :=
  inf_top_eq _

def jointNode (N : GI.Vector.Affine.Frame.{0,0} p P d) : List (Probe N.G) → Node N.G (Fintype.card P)
  | [] => topNode N
  | u::l => shrink N u (jointNode N l)

theorem joint_group (l : List (Probe N.G)) : (jointNode N l).group = joint l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change u.view.toPerm.ker ⊓ (jointNode N l).group = _
    rw [ih,joint]

end Cut

end Mixed
end GI.LogSquared.Positions
end

