module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimarySource
public import Isomorphism.LogSquared.FrameRAM.HomogeneousData
public import GIReduce.LogSquared.Positions.TreeCutAligned

@[expose] public section

/-! # Affine comparisons on arbitrary numbered subgroups -/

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
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
variable {w : Route} {s : Source w}

structure Equation {w : Route} (s : Source w) where
  V : Type
  [additive : AddCommGroup V]
  [space : Module (ZMod w.p) V]
  n : ℕ
  b : Basis (Fin n) (ZMod w.p) V
  E : Cut.Equation (ZMod w.p) s.G V

attribute [instance] Equation.additive Equation.space

namespace Equation
variable (d : Equation s)

abbrev ρ := d.E.linear
abbrev f := d.E.delta
abbrev y := d.E.target
abbrev fibre := Cut.fibre d.E
abbrev finite : Module.Finite (ZMod w.p) d.V := Module.Finite.of_basis d.b
attribute [local instance] finite

def silent : Prop := ∀ g ∈ s.f.ker, ∀ v, d.ρ.act g v = v
def still : Prop := ∀ g ∈ s.f.ker, d.f g = 0

abbrev call : Homogeneous.Call where
  p := w.p
  W := d.V
  n := d.n
  b := d.b
  G := s.G
  u := s.route
  move := d.ρ.homogenize d.f d.E.law
  goal := d.y

def trivialize {p n : ℕ} [Fact p.Prime] {K U : Type} [Group K]
    (q : Passive.Cyclic (ZMod p) K n U) : Passive.Cyclic (ZMod p) K n Unit where
  H := q.H
  incl := q.incl
  injective := q.injective
  seeds := q.seeds
  F := q.F
  V := q.V
  C := q.C
  task := q.task
  x := q.x
  y := q.y
  size := q.size
  restore := fun _ => ()

def piece : Piece w where
  d := finrank (ZMod w.p) (d.V × ZMod w.p)
  j := trivialize (differenceJob (ZMod w.p) d.call.request s.incl s.inj s.seeds)
  bases := ⟨1,1,d.n+1,Double.Base.prime w.p,Homogeneous.scalar w.p d.V,
    Homogeneous.joined d.b⟩

theorem scalar (h : d.silent) (t : d.still) : d.piece.scalar := by
  intro g hg
  have hk : g ∈ s.f.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  refine ⟨1,fun v => ?_⟩
  change d.V × ZMod w.p at v
  change (d.ρ.act g v.1 + v.2 • d.f g, v.2) = (1 : ZMod w.p) • v
  rw [h g hk,t g hk,smul_zero,add_zero,one_smul]

theorem exact_call : d.call.node.solutions = d.fibre := by
  rw [Homogeneous.Call.solutions]
  ext g
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Lifts.necessary d.call.move (0,1) (d.y,1) g h
    change ZMod w.p at a
    change a • ((d.ρ.homogenize d.f d.E.law).act g (0,1)) = (d.y,1) at ha
    rw [LinearRight.homogenize_one] at ha
    have e : a*1 = 1 := congrArg Prod.snd ha
    rw [mul_one] at e
    rw [e,one_smul] at ha
    have k : d.ρ.act g 0 + d.f g = d.y := congrArg Prod.fst ha
    rwa [map_zero,zero_add] at k
  · intro h
    apply Lifts.sufficient d.call.move (0,1) (d.y,1)
    change (d.ρ.act g 0 + (1 : ZMod w.p) • d.f g,(1 : ZMod w.p)) = _
    rw [one_smul,map_zero,zero_add,show d.f g = d.y from h]

end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
