module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationLift
public import GIMachine.Quartic.Elimination.Fixed

@[expose] public section

/-! # Take the full fixed space of the normal kernel on successive quotients -/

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
namespace Equation
variable {w : Route} {s : Source w} {d : Equation s}
variable (d : Equation s)

abbrev motion := d.ρ.comap s.f.ker.subtype
abbrev addFixed (rs : List d.V) := fixedRows d.motion (BasisRAM.axes d.b) d.generators rs

def layers : ℕ → List d.V
  | 0 => []
  | j+1 => d.addFixed (layers j)

def level (j : ℕ) := rowSpan (ZMod w.p) (d.layers j)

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
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
