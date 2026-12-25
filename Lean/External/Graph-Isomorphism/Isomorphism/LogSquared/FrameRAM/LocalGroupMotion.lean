module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupCut

@[expose] public section

/-! # Reading the graded action on the fixed vector and dual lists -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}

def Space.vary (b : Space) (σ : b.Motion) : Space := { b with act := σ }

theorem Paired.vary (d : Paired Γ f) (u : MotionRead Γ ρ) :
    Paired Γ (a := fun i => (a i).vary (ρ i)) (fun i => f i) := by
  refine ⟨⟨d.order,d.degree,?_,?_,?_,?_⟩,d.length,?_⟩
  · intro β Δ e inc
    exact d.product inc
  · intro β Δ e inc
    exact d.plus inc
  · intro β Δ e inc
    exact d.line inc
  · intro β Δ e inc g hg x y hx hy
    exact Read.equal (u.move inc g hg x hx) hy
  · intro β Δ e inc
    exact d.vanishes inc

variable {p r W : α → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (a i).F (p i)]

def Space.graded (b : Space) (l : b.DualList) (p : ℕ) [Fact p.Prime] [CharP b.F p] :=
  ((b.index l).result b.act p)

theorem Paired.graded (d : Paired Γ f) (b : Allowance Γ r W) (h : ∀ i, (a i).width ≤ r i) :
    Paired Γ (a := fun i => (a i).vary ((a i).graded (f i) (p i)).τ) (fun i => f i) :=
  d.vary (Tape.result (p := p) d.toRead (d.index b h) (MotionRead.initial d.toRead))
end Local

end Node

end GI.LogSquared.FrameRAM
end
