module

public import Isomorphism.LogSquared.FrameRAM.GradeWindow

@[expose] public section

/-! # Read both directions of the quotient chart and the aligned ambient space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections

variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A V : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (A i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (V i)]
    {w : ∀ i, Window (p i) (A i) (V i)}

abbrev ambient {p : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (z : Window p A V) : Submodule (ZMod p) (V ⧸ z.low.restrictScalars (ZMod p)) :=
  z.space.restrictScalars (ZMod p)

structure Access (Γ : Formula.Context α) (w : ∀ i, Window (p i) (A i) (V i)) : Prop where
  base : Shown Γ (fun i => (w i).base)
  low : Word Γ (fun i => matrix (w i).base (w i).lowRows)
  high : Word Γ (fun i => matrix (w i).base (w i).highRows)
  cyclic : Word Γ (fun i => matrix (w i).base (w i).xs)

namespace Access
variable (h : Access Γ w)
include h

theorem project : Map Γ (fun i => (w i).base) (fun i => (w i).quotient)
    (fun i => (w i).project) :=
  FactorSpace.projection h.base (fun i => (w i).lowRows) (fun i => (w i).low_span) h.low

theorem sectionMap : Map Γ (fun i => (w i).quotient) (fun i => (w i).base)
    (fun i => (w i).sectionMap) :=
  FactorSpace.embedding h.base (fun i => (w i).lowRows) (fun i => (w i).low_span) h.low

theorem band : Word Γ (fun i => matrix (w i).quotient (w i).layerRows) :=
  h.project.pushRows (fun i => (w i).highRows) h.high

theorem left : Word Γ (fun i => matrix (w i).quotient (w i).sourceRows) :=
  h.project.pushRows (fun i => (w i).xs) h.cyclic

theorem embed : Map Γ (V := fun i => ambient (w i)) (fun i => (w i).basis) (fun i => (w i).quotient)
    (fun i => (ambient (w i)).subtype) :=
  h.project.target.embedded (fun i => ambient (w i))
    (fun i => (w i).spaceRows) (fun i => (w i).space_span)
    (Elimination.append_rows (xs := fun i => (w i).sourceRows)
      (ys := fun i => (w i).layerRows) h.left h.band)

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Access Δ (fun i => w (e i)) :=
  ⟨h.base.weaken inc,h.low.weaken inc,h.high.weaken inc,h.cyclic.weaken inc⟩

end Access
end Powers.Window

end GI.LogSquared.FrameRAM
end
