module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsGraded

@[expose] public section

/-! # Descend through the complete fixed-space flag and retain all transporters -/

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
namespace Read
variable (h : Read Γ r)
include h

theorem step (simple : SimpleService) (k : Endpoints Γ w)
    (hp : ∀ i, IsPGroup (w i).p (w i).forth.ker) {j : α → ℕ} (hj : Num Γ j)
    (q : Answer Γ s (fun i => (r i).high ((d i).layer (j i+1)))) :
    Answer Γ s (fun i => (r i).high ((d i).layer (j i))) := by
  have z := h.data.layer hj
  have l : Equation.Split Γ (fun i => floor (d i) (j i)) :=
    ⟨z.up,z.projection.pushRows _ (h.data.level (hj.add (Num.const Γ 1)))⟩
  exact ((h.up z).after l simple k hp (fun i => quiet _ _)
    (q.change (fun i => ((r i).descends _).symm))).change (fun i => (r i).up_eq _)

theorem solve (simple : SimpleService) (k : Endpoints Γ w)
    (hp : ∀ i, IsPGroup (w i).p (w i).forth.ker) :
    Answer Γ s (fun i => (r i).hit) := by
  let A := fun i j => (r i).high ((d i).layer ((d i).n-j))
  have init (i : α) : A i 0 = Set.univ := (r i).start_eq ((s i).primary (hp i))
  refine (h.data.source.loop h.data.base.size A init ?_).change (fun i => ?_)
  · intro β Δ e inc j hj a
    let m := fun i => (d (e i)).n - ((j i).val+1)
    apply (h.pull inc).step simple (k.pull inc) (fun i => hp (e i)) (j := m)
      ((h.data.base.size.weaken inc).sub (hj.add (Num.const Δ 1)))
    apply a.change
    intro i
    have z : (d (e i)).n - (j i).val = m i + 1 := by
      unfold m
      have t : (j i).val < (d (e i)).n := (j i).isLt
      omega
    dsimp only [A]
    rw [z]
  dsimp only [A]
  rw [Nat.sub_self,end_eq]

end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
