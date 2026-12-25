module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationLift

@[expose] public section

/-! # The fixed-vector series of the linear kernel on an affine module -/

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
namespace Equation
variable {s : Session} {d : Equation s}
variable (d : Equation s)

abbrev motion := d.ρ.comap s.f.ker.subtype
abbrev addFixed (rs : List d.V) := fixedRows d.motion (BasisRAM.axes d.b) d.generators rs

def layers : ℕ → List d.V
  | 0 => []
  | j+1 => d.addFixed (layers j)

def level (j : ℕ) := rowSpan (ZMod s.p) (d.layers j)

theorem bottom : d.level 0 = ⊥ := by simp [level,layers,rowSpan]

theorem next_iff (j : ℕ) (h : d.ρ.Stable (d.level j)) (v : d.V) :
    v ∈ d.level (j+1) ↔ ∀ g ∈ s.f.ker, d.ρ.act g v - v ∈ d.level j := by
  rw [level,layers,addFixed,fixedRows_correct]
  constructor
  · intro a g hg
    exact d.motion.generators_fixed (d.level j) (fun g => h g.val) d.generators
      (asMembers_generated _ _ _) v a ⟨g,hg⟩
  intro a t _
  exact a t.val t.property

theorem normal (j : ℕ) : d.ρ.Stable (d.level j) := by
  induction j with
  | zero => rw [d.bottom]; exact fun g => Submodule.map_bot _
  | succ j h =>
    have act (g : s.G) (v : d.V) (hv : v ∈ d.level (j+1)) : d.ρ.act g v ∈ d.level (j+1) := by
      apply (d.next_iff j h _).mpr
      intro t ht
      have e := (d.next_iff j h _).mp hv (g*t*g⁻¹) (Subgroup.Normal.conj_mem t ht g)
      refine (h g).le ⟨_,e,?_⟩
      rw [map_sub,← d.ρ.act_mul,inv_mul_cancel_right,d.ρ.act_mul]
    intro g
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact act _ _ hv
    intro v hv
    exact ⟨_,act g⁻¹ _ hv,by rw [← d.ρ.act_mul,inv_mul_cancel,d.ρ.act_one]⟩

theorem fixed (j : ℕ) (x : d.V) (hx : x ∈ d.level (j+1)) :
    ∀ g ∈ s.f.ker, d.ρ.act g x - x ∈ d.level j :=
  (d.next_iff j (d.normal j) x).mp hx

theorem nested (j : ℕ) : d.level j ≤ d.level (j+1) := by
  intro x hx
  exact (d.next_iff j (d.normal j) x).mpr fun g _ =>
    (d.level j).sub_mem ((d.normal j g).le ⟨x,hx,rfl⟩) hx

def layer (j : ℕ) : Slice d := ⟨d.level j,d.normal j,d.layers j,rfl⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
