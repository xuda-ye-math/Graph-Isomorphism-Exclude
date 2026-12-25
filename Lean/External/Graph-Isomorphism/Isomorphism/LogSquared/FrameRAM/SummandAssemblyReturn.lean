module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyLeft
public import GIReduce.LogSquared.Positions.TreePassiveRoundProject

@[expose] public section

/-! # Project a complete transporter and compress on the retained domain -/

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
open GI.FiniteAlgebra.Dispatch GI.Service GI.Position GI.RAM.QuarticProjection
attribute [local instance] jointDefect_normal
variable (a : Assembly)

abbrev kept : Domain a.s.group (Fin a.N) := a.s.v.panelDomain.restrict a.s.group

abbrev descend (z : Option (GeneratorCoset a.B)) :=
  backList a.s.reduce a.product a.kept z

theorem descend_exact {S : Set a.s.group} (z : Option (GeneratorCoset a.B))
    (hz : answers z = a.back ⁻¹' S) : answers (a.descend z) = S :=
  backList_exact a.s.reduce a.product a.kept
    (a.axis.alpha_onto a.pairs) z hz

theorem descend_short (z : Option (GeneratorCoset a.B)) :
    BudgetTest.Short (a.descend z) :=
  backList_short a.s.reduce a.product a.kept z

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem descend (z : ∀ i, Option (GeneratorCoset (a i).B))
    (v : Word Γ (fun i => Solvable.reply (a i).act (z i))) :
    Word Γ (fun i => Solvable.reply (a i).s.act ((a i).descend (z i))) := by
  have p := h.project z v
  let w := fun i => Result.shift (a i).back 1 (z i)
  have k := Cyclic.shorten (Γ := Γ) (G := fun i => ↥(a i).s.group)
    (n := fun i => (a i).N) (fun i => (a i).s.act) (fun i => (a i).injective)
    (fun i => (a i).kept.member) (fun i => (a i).kept.member_iff) w h.degree p
  exact Word.congr k (fun _ => rfl)
end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
