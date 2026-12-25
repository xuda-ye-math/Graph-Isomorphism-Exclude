module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquation

@[expose] public section

/-! # Read the displacement and its linear part in the same coordinates -/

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
structure Read (Γ : Formula.Context α) {w : α → Route} {s : ∀ i, Source (w i)}
    (d : ∀ i, Equation (s i)) : Prop where
  source : Primary.Shown Γ s
  base : BasisRAM.Shown Γ (fun i => (d i).b)
  target : Word Γ (fun i => vector (d i).b (d i).y)
  action : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (s (e i)).G, Scan.Table Δ (fun i => (s (e i)).old (g i)) →
    BasisRAM.Map Δ (fun i => (d (e i)).b) (fun i => (d (e i)).b)
      (fun i => (d (e i)).ρ.act (g i))
  change : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (s (e i)).G, Scan.Table Δ (fun i => (s (e i)).old (g i)) →
      Word Δ (fun i => vector (d (e i)).b ((d (e i)).f (g i)))

variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (w := w ∘ e) (s := fun i => s (e i)) (fun i => d (e i)) := by
  refine ⟨h.source.pull inc,h.base.weaken inc,h.target.weaken inc,?_,?_⟩
  · intro γ Ω j sub
    exact h.action (e := e ∘ j) ⟨sub.port ∘ inc.port,fun z i =>
      (sub.value (inc.port z) i).trans (inc.value z (j i))⟩
  intro γ Ω j sub
  exact h.change (e := e ∘ j) ⟨sub.port ∘ inc.port,fun z i =>
      (sub.value (inc.port z) i).trans (inc.value z (j i))⟩

open LinearizationRAM

theorem view : Homogeneous.Call.View Γ (fun i => (d i).call) := by
  have u := (Homogeneous.ground h.base.prime).one
  refine ⟨h.base.prime,h.base.size,h.source.m,h.source.src,?_,?_,?_⟩
  · exact Product.pair (Elimination.zero_row _ h.base.width) u
  · exact Product.pair h.target u
  intro β Δ e inc g x hg hx
  have b := h.base.weaken inc
  obtain ⟨v,r⟩ := LinearizationRAM.Product.split (b := fun i => Double.Base.prime (w (e i)).p)
    b (v := x) hx
  exact LinearizationRAM.Product.pair
    (Homogeneous.add b ((h.action inc g hg).apply _ v) (h.change inc g hg) r) r

attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower
theorem stop (k : Endpoints Γ w) (a : ∀ i, (d i).silent) (b : ∀ i, (d i).still) :
    Answer Γ s (fun i => (d i).fibre) := by
  have u := h.view.data
  have t : Data Γ (fun i => (d i).piece.node) :=
    ⟨u.field,u.n,u.m,u.degree,u.seeds,u.left,u.right,@u.move,@u.applyCoeff⟩
  have z := k (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun i => (d i).piece)
    (fun i => (d i).scalar (a i) (b i)) t (u.algebra (fun i => (d i).call.faithful))
  obtain ⟨r,v,q⟩ := z
  exact ⟨r,v,fun i => (q i).trans (d i).exact_call⟩

end Read
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
