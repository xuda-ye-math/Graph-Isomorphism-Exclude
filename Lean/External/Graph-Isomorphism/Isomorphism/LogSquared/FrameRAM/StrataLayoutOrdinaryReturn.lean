module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRange

@[expose] public section

/-! # Recover the answer from the range without changing any stored permutation -/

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

namespace Session
variable (s : Session)

theorem identical (a : GeneratorCoset s.incl.range) :
    (a.project s.back).project s.old = a.project s.action := by
  simp only [GeneratorCoset.project,List.map_map,Function.comp_def,s.table]

theorem reply (z : Option (GeneratorCoset s.incl.range)) :
    Solvable.reply s.action z =
      Solvable.reply s.old (z.map (GeneratorCoset.project s.back)) := by
  cases z <;> simp only [Solvable.reply,Option.map,s.identical]

theorem transfer (A : Set s.G) (z : Option (GeneratorCoset s.incl.range))
    (h : answers z = s.back ⁻¹' A) :
    answers (z.map (GeneratorCoset.project s.back)) = A := by
  have e : answers (z.map (GeneratorCoset.project s.back)) = s.back '' answers z := by
    cases z with
    | none => exact (Set.image_empty _).symm
    | some a => exact a.project_correct _
  rw [e,h]
  exact Set.image_preimage_eq _ (show Function.Surjective s.back from s.copy.symm.surjective)

variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {c : α → Control}
  {w m : α → ℕ} {f : α → Policy} {A : ∀ i, Set (s i).G}

theorem returnRange (h : Response Γ c w f m (fun i => (s i).action)
    (fun i => (s i).back ⁻¹' A i)) : Response Γ c w f m (fun i => (s i).old) A := by
  obtain ⟨l,z,k,r⟩ := h
  refine ⟨l,fun i => ⟨(z i).val.map (GeneratorCoset.project (s i).back),
    (s i).transfer _ _ (z i).property⟩,?_,r⟩
  rw [show (fun i => Solvable.reply (s i).old ((z i).val.map (GeneratorCoset.project (s i).back))) =
    (fun i => Solvable.reply (s i).action (z i).val) from funext (fun i => ((s i).reply _).symm)]
  exact k

end Session

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
