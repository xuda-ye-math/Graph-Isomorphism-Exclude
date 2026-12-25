module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBind
public import Isomorphism.LogSquared.FrameRAM.PassSpace

@[expose] public section

/-! # Compress the retained exact reply at each step of a bounded pass -/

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
open Blocks.Sections
namespace Session
variable (s : Session) {A : Set s.G}
def packed (r : Option (GeneratorCoset s.G)) (q : answers r = A) : Stack.Reply A := by
  refine ⟨r.map (fun c => ⟨compressGenerators c.generators,c.rep⟩),?_,?_⟩
  · rw [← q]
    cases r with
    | none => rfl
    | some c =>
      change RightSet (listGroup (compressGenerators c.generators)) c.rep =
        RightSet (listGroup c.generators) c.rep
      rw [listGroup_compressGenerators]
  intro c hc
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order groupMember_spec g.generators).trans (Subgroup.card_le_card_group _)

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {A D : ∀ i, Set (s i).G} {m n : α → ℕ}

theorem short {c : α → Control} {w : α → ℕ} {f : α → Policy}
    (k : Read Γ s) (h : Response Γ c w f m (fun i => (s i).old) A) :
    Paid Γ c w f m (Y := fun i => Stack.Reply (A i))
      (fun i r => Solvable.reply (s i).old r.answer) := by
  apply Paid.after h
  intro y
  let z := fun i => (y i).val
  let Ω := Γ.adjoin (fun i => Solvable.reply (s i).old (z i))
  refine ⟨fun i => (s i).packed _ (y i).property,?_⟩
  exact GI.RAM.QuarticProjection.Cyclic.shorten (Γ := Ω)
    (fun i => (s i).old) (fun i => (s i).faithful)
    (fun _ => groupMember) (fun _ => groupMember_spec) z
    (k.degree.pull id some (fun _ _ => rfl)) (Word.input Ω none)
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
