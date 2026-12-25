module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquation
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryScalar
public import Isomorphism.LogSquared.FrameRAM.ColumnLine

@[expose] public section

/-! # The last coordinate forces the scalar of an affine witness to be one -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Session
variable (s : Session)

abbrev panel := activePanel s.q.d.b threshold s.q.count
def label : s.G →* Full s.panel.T (Fin s.a.degree) :=
  (1 : s.G →* (∀ i, s.panel.T i)).prod s.old

def route : Stacks.Route s.G where
  Y := Fin s.a.degree
  z := activeLimits s.q.d.b threshold
  panel := s.panel
  incl := s.label
  injective := fun _ _ e => s.faithful (congrArg Prod.snd e)
  degree := s.a.degree
  act := s.old
  faithful := s.faithful
  seeds := s.seeds

end Session

namespace Equation
variable {s : Session} (d : Equation s)
attribute [local instance] finite
abbrev call : Homogeneous.Call where
  p := s.p
  W := d.V
  n := d.n
  b := d.b
  G := s.G
  u := s.route
  move := d.ρ.homogenize d.f d.E.law
  goal := d.y

def piece : Comparison where
  a := s.a
  m := finrank (ZMod s.p) (d.V × ZMod s.p)
  j := Summand.Assembly.Primary.Equation.trivialize (differenceJob (ZMod s.p) d.call.request s.incl s.injective s.seeds)
  bases := ⟨1,1,d.n+1,Double.Base.prime s.p,Homogeneous.scalar s.p d.V,
    Homogeneous.joined d.b⟩

theorem scalar (h : d.silent) (t : d.still) : d.piece.scalar := by
  intro g hg
  have hk : g ∈ s.f.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  refine ⟨1,fun v => ?_⟩
  change d.V × ZMod s.p at v
  change (d.ρ.act g v.1 + v.2 • d.f g, v.2) = (1 : ZMod s.p) • v
  rw [h g hk,t g hk,smul_zero,add_zero,one_smul]

theorem exact_call : d.call.node.solutions = d.fibre := by
  rw [Homogeneous.Call.solutions]
  ext g
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Lifts.necessary d.call.move (0,1) (d.y,1) g h
    change ZMod s.p at a
    change a • ((d.ρ.homogenize d.f d.E.law).act g (0,1)) = (d.y,1) at ha
    rw [LinearRight.homogenize_one] at ha
    have e : a*1 = 1 := congrArg Prod.snd ha
    rw [mul_one] at e
    rw [e,one_smul] at ha
    have k : d.ρ.act g 0 + d.f g = d.y := congrArg Prod.fst ha
    rwa [map_zero,zero_add] at k
  · intro h
    apply Lifts.sufficient d.call.move (0,1) (d.y,1)
    change (d.ρ.act g 0 + (1 : ZMod s.p) • d.f g,(1 : ZMod s.p)) = _
    rw [one_smul,map_zero,zero_add,show d.f g = d.y from h]


end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
