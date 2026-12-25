module

public import Isomorphism.LogSquared.FrameRAM.LocalModelLetters
public import GIReduce.LogSquared.Positions.TreeDualDetectPick

@[expose] public section

/-! # Selecting a minimum stable space on which a given subgroup acts nontrivially -/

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
open GI.Linear

variable {t : ∀ i, Flag.Index (a i).F (a i).V}
namespace Indexed
variable (z : Indexed Γ (a := a) t) (d : Paired Γ f) (m : Member Γ S)
include z d m

theorem good (u : Known Γ U) : Num Γ (fun i => bit (Detect.Good (a i).act (S i) (U i))) :=
  bit_and (z.piece d.toRead (MotionRead.initial d.toRead) (Known.bot d.toRead) u)
    (bit_not (u.le d.toRead (m.stationary d)))

theorem atom (e : ∀ i, ∃ Y, Detect.Good (a i).act (S i) Y) :
    Known Γ (a := a) (fun i =>
      (Detect.pickedAtom (a i).act (S i) (t i) (e i)).restrictScalars (a i).F) := by
  let n := fun i => (t i).n
  let j : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have eq : (fun i => (Detect.pickedAtom (a i).act (S i) (t i) (e i)).restrictScalars (a i).F) =
      (fun i => (t i).select (Detect.Good (a i).act (S i)) (e i)) :=
    funext fun _ => Detect.picked_eq _ _ _ _
  rw [eq]
  exact z.choose (fun i => Detect.Good (a i).act (S i)) e
    ((z.pull j).good (d.lift n) (m.pull j) z.columns)
end Indexed
end Local

end Node

end GI.LogSquared.FrameRAM
end
