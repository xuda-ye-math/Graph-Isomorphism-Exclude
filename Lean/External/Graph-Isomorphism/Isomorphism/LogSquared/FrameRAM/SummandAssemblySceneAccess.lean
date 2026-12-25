module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySceneInput
public import Isomorphism.LogSquared.FrameRAM.AlignMove

@[expose] public section

/-! # Charge the bridge generators and the restricted matrix action on each translated input -/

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
attribute [local instance] jointDefect_normal
namespace Scene
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower
variable {d : α → Scene} (h : Read Γ (fun i => (d i).a))
    (data : Data Γ (fun i => (d i).src))
    (alg : Nonunit.Visible Γ (fun i => (d i).src.scalarBasis))
include h

theorem input (t : ∀ i, (d i).src.H)
    (ht : Scan.Table Γ (fun i => (d i).src.act (t i)))
    (z : Data Γ (fun i => (d i).src))
    (u : Nonunit.Visible Γ (fun i => (d i).src.scalarBasis)) :
    Data Γ (fun i => ((d i).start (t i)).before) := by
  have y := z.shiftTarget t (fun _ => 1) ht u.one
  refine ⟨z.field,z.n,z.m,h.degreeTotal,h.basis,z.left,y,?_,?_⟩
  · intro β Δ e inc g x hg hx
    have p := (h.pull inc).earlier g hg
    exact z.move inc (fun i => ((d (e i)).a.back (g i)).val) x p hx
  intro β Δ e inc j x hj hx
  exact z.applyCoeff inc j x hj hx

theorem result (t : ∀ i, (d i).src.H)
    (z : Solved Γ (fun i => ((d i).start (t i)).before)) :
    ∃ q : ∀ i, Option (GeneratorCoset (d i).a.s.group),
      Word Γ (fun i => Solvable.reply (d i).a.s.act (q i)) ∧
      ∀ i, answers (q i) = (d i).target (t i) := by
  obtain ⟨r,hr,ok⟩ := z
  let Ω := Γ.adjoin (fun i => Solvable.reply (d i).a.act (r i))
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  refine ⟨fun i => (d i).a.descend (r i),?_,fun i => (d i).project (t i) (r i) (ok i)⟩
  exact hr.letWord ((h.pull inc).descend r (Word.input Ω none))
end Scene
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
