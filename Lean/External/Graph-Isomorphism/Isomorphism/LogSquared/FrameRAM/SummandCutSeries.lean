module

public import Isomorphism.LogSquared.FrameRAM.SummandCutDefect

@[expose] public section

/-! # Perform the derived-series and commutator calculations on the displayed lists -/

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
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
variable {s : α → Division}

theorem asView (l : ∀ i, List (s i).group) :
    PermList Γ (fun i => (l i).map (s i).act) ↔
      PermList Γ (fun i => (l i).map (s i).view.act) := by
  have he (i : α) := congrArg (fun f : (s i).group →* Perm (s i).v.degree =>
    (Codec.permutation _).list.put ((l i).map f)) (s i).displayed
  exact ⟨fun h => Word.congr h (fun i => (he i).symm),fun h => Word.congr h he⟩

namespace Read
variable {main : CFSG} (h : Read Γ main s)
include h

theorem finalRows (j : ∀ i, (s i).live)
    (hj : Num Γ (fun i => Roster.rank (s i).order (j i))) :
    PermList Γ (fun i => ((s i).finalRows (j i)).map (s i).act) :=
  (asView (s := s) _).mpr (Series.derive (fun i => (s i).view)
    (fun i => pureGroup (s i).π (j i)) (fun i => (s i).pure (j i))
    (fun i => (s i).pure_correct (j i)) h.degree
    ((asView (s := s) _).mp (h.pure j hj)))

theorem brackets (l : ∀ i, List (s i).group)
    (hl : PermList Γ (fun i => (l i).map (s i).act)) (j : ∀ i, (s i).live)
    (hj : Num Γ (fun i => Roster.rank (s i).order (j i))) :
    PermList Γ (fun i => ((s i).brackets (l i) (j i)).map (s i).act) :=
  (asView (s := s) _).mpr (Series.bracket (fun i => (s i).view) l
    (fun i => (s i).finalRows (j i)) (fun i => (s i).radicalRows)
    h.degree ((asView (s := s) _).mp hl) ((asView (s := s) _).mp (h.finalRows j hj))
    ((asView (s := s) _).mp h.radical))

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
