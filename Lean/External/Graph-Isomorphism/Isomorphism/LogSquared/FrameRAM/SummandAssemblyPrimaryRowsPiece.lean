module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsPad

@[expose] public section

/-! # A scalar request for an arbitrary pair of column spaces -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base
namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
attribute [local instance] Equation.finite Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

abbrev count := r.xs.length + r.ys.length
abbrev dom := Pi.basisFun (ZMod w.p) (Fin r.count)
abbrev frame := EvaluationRAM.Rectangle.basis r.dom d.b
abbrev ring := EvaluationRAM.Rectangle.basis r.dom r.dom

def linear (d : Equation s) : ProjectiveRight (ZMod w.p) s.G d.V where
  act g := LinearEquiv.ofBijective (d.ρ.act g) (d.ρ.bijective g)
  act_mul g h := ⟨1,fun x => by rw [Units.val_one,one_smul]; exact d.ρ.act_mul g h x⟩

def test : Passive.Cyclic (ZMod w.p) w.B (r.count*d.n) Unit where
  H := s.G
  incl := s.incl
  injective := s.inj
  seeds := s.seeds
  F := ZMod w.p
  V := Stack.Rows (ZMod w.p) d.V r.count
  C := End (ZMod w.p) (Fin r.count → ZMod w.p)
  task := Stack.context _ (linear d) d.ρ.act_one
  x := rect r.xs w.p r.count
  y := rect r.ys w.p r.count
  size := by rw [finrank_self,one_mul,Stack.dimension d.b]
  restore := fun _ => ()

def piece : Piece w where
  d := r.count*d.n
  j := r.test
  bases := ⟨1,r.count*r.count,d.n*r.count,Double.Base.prime w.p,r.ring,r.frame⟩

theorem scalar (h : d.silent) : r.piece.scalar := by
  intro g hg
  have hk : g ∈ s.f.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  refine ⟨1,fun x => ?_⟩
  change (Fin r.count → ZMod w.p) →ₗ[ZMod w.p] d.V at x
  exact (LinearMap.ext (show ∀ v, (d.ρ.act g).comp x v = x v from fun v => h g hk (x v))).trans
    (one_smul (ZMod w.p) x).symm

theorem answer : r.piece.node.solutions = r.hit := by
  change mixedSet (Stack.action _ (linear d)) (End _ (Fin r.count → ZMod w.p))
    (rect r.xs w.p r.count) (rect r.ys w.p r.count) = _
  refine (Cut.column_labels (linear d) (rect r.xs w.p r.count) (rect r.ys w.p r.count)).trans ?_
  rw [rect_range (p := w.p) r.xs (Nat.le_add_right r.xs.length r.ys.length),
    rect_range (p := w.p) r.ys (Nat.le_add_left r.ys.length r.xs.length)]
  rfl

end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
