module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRows

@[expose] public section

/-! # Read rows under quotient projection and coset restriction -/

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
namespace Rows
structure Read (Γ : Formula.Context α) {w : α → Route}
    {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)} (r : ∀ i, Rows (d i)) : Prop where
  data : Equation.Read Γ d
  xs : Word Γ (fun i => matrix (d i).b (r i).xs)
  ys : Word Γ (fun i => matrix (d i).b (r i).ys)

end Rows

namespace Rows
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}
namespace Read
variable (v : Read Γ r)
include v

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (w := w ∘ e) (s := fun i => s (e i)) (d := fun i => d (e i))
      (fun i => r (e i)) := ⟨v.data.pull inc,v.xs.weaken inc,v.ys.weaken inc⟩

variable (c : ∀ i, GeneratorCoset (s i).G)
    (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (h : Primary.Shown Γ (fun i => (s i).tail (c i)))

include h hr in
theorem tail : Read Γ (fun i => (r i).tail (c i)) := by
  have e : Scan.Table Γ (fun i => (s i).old (c i).rep⁻¹) :=
    Word.congr (hr.inv v.data.source.m) fun i => by simp only [map_inv]
  exact ⟨v.data.tail c hr h,v.xs,(v.data.action (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => (c i).rep⁻¹) e).pushRows _ v.ys⟩

variable {u : ∀ i, (d i).Slice} (z : Equation.Split Γ u)
include z

theorem up : Read Γ (fun i => (r i).up (u i)) :=
  ⟨z.up,z.projection.pushRows _ v.xs,z.projection.pushRows _ v.ys⟩

omit v in
include h hr in
theorem carry : Equation.Split Γ (fun i => Rows.carry (u i) (c i)) :=
  ⟨z.data.tail c hr h,z.rows⟩
end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
