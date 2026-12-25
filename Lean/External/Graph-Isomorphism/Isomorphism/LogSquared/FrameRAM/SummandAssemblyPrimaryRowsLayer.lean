module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsSmall

@[expose] public section

/-! # Read the intersection subproblem and supply it to a scalar comparison -/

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
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}

variable {u : ∀ i, (d i).Slice}

def SimpleService : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {w : α → Route} {s : ∀ i, Source (w i)}
    {d : ∀ i, Equation (s i)} {r : ∀ i, Rows (d i)},
    Endpoints Γ w → Read Γ r → (∀ i, (d i).silent) → Answer Γ s (fun i => (r i).hit)

namespace Read
variable (z : Equation.Split Γ u)
include z

theorem plain : Equation.Read Γ (fun i => Rows.plain (u i)) := by
  have b := z.embed.source
  refine ⟨z.data.source,b,Elimination.zero_row _ b.width,?_,?_⟩
  · intro β Δ e inc g hg
    have m := (z.pull inc).embed
    exact (m.thenMap (z.data.action inc g hg)).factor m
      (fun i => (u (e i)).U.subtype_injective)
      (fun i => (Rows.plain (u (e i))).ρ.act (g i)) (fun _ _ => rfl)
  intro β Δ e inc _ _
  exact Elimination.zero_row _ (b.width.weaken inc)

theorem within (x : ∀ i, List (d i).V)
    (hx : Word Γ (fun i => matrix (d i).b (x i))) :
    Word Γ (fun i => matrix (u i).innerBasis.2 (onBand (u i) (x i))) := by
  apply z.embed.pullRows (fun i => (u i).U.subtype_injective)
  apply Word.congr ((BasisRAM.Map.identity z.data.base).slice _ z.rows _ hx)
  intro i
  exact congrArg (matrix _) (onBand_map _ _).symm

variable (h : Read Γ r)
include h

theorem inner : Read Γ (fun i => (r i).inner (u i)) :=
  ⟨plain z,within z _ h.xs,within z _ h.ys⟩

theorem after (simple : SimpleService) (k : Endpoints Γ w)
    (hp : ∀ i, IsPGroup (w i).p (w i).forth.ker) (quiet : ∀ i, Quiet (u i))
    (a : Answer Γ s (fun i => (r i).high (u i))) : Answer Γ s (fun i => (r i).hit) := by
  apply h.solveEdges z k hp
  apply a.bind h.data.source (fun _ => Set.inter_subset_right)
  intro β Δ e inc c hc hr t
  have v := (h.pull inc).tail c hr t
  have m := carry c hr t (z.pull inc)
  have y := simple (k.pull inc) (inner m v) (fun i =>
    silenced _ (quiet_tail (u (e i)) (quiet (e i)) (c i)))
  exact y.change (fun i => (inner_eq _ _).trans ((r (e i)).after_high _ _ (hc i)))

end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
