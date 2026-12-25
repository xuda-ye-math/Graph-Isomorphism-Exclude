module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.Ordinary.RowLinks.Relations
public import Isomorphism.First.Quartic.Ordinary.RowPull.Answer
public import Isomorphism.First.Quartic.Ordinary.RowPull.Projection
public import Isomorphism.First.Quartic.Ordinary.RowProgram.Finish
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Request
public import GIReduce.Bound.Height.Joined.Stage

@[expose] public section

/-!
# The two genuine late restoration inputs

The semantic schedule carries its classification and height proofs.
Only the measured record enters the formulas. The two relation lists
are computed independently from the visible sides of that record.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows (Measured)

structure Supported extends Entry true where
  main : GI.CFSG.Factors
  estimates : GI.Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor

namespace Supported

variable (r : Supported)

abbrev joined := r.x.s.joined r.x.w r.main r.estimates
abbrev LateValue := GeneratorCoset (r.A.Product r.B)
abbrev lateNumbered := r.A.covers r.B
abbrev lateFirst := MonoidHom.fst r.A.projection.hull r.B.projection.hull
abbrev lateSecond := MonoidHom.snd r.A.projection.hull r.B.projection.hull

def lateWord (z : r.LateValue) := Pullback.coset r.lateNumbered.action z

abbrev firstLate (z : r.LateValue) : r.joined.Ticket := .first z
abbrev secondLate (z : r.LateValue) : r.joined.Ticket := .second z

abbrev left : Rows.LateSide := ⟨r.x,r.A⟩
abbrev right : Rows.LateSide := ⟨r.x,r.B⟩

variable {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (h : Measured Γ (fun i => (x i).x))
    (o : First.Quartic.Inflation.Affine.Height.Operations)

include h o

theorem leftRelations : PermList Γ (fun i => (x i).joined.first.relations.map
    (x i).A.presented.permutation) := by
  have g : Rows.LateSide.Given Γ (fun i => (x i).left) := ⟨h,h.left o⟩
  exact g.relations o

theorem rightRelations : PermList Γ (fun i => (x i).joined.second.relations.map
    (x i).B.presented.permutation) := by
  have g : Rows.LateSide.Given Γ (fun i => (x i).right) := ⟨h,h.right o⟩
  exact g.relations o

variable (z : ∀ i, (x i).LateValue) (hz : Word Γ (fun i => (x i).lateWord (z i)))

include hz

theorem lateColumns :
    Word Γ (fun i => Pullback.coset
      ((x i).A.presented.permutation.comp (x i).lateFirst) (z i)) ∧
    Word Γ (fun i => Pullback.coset
      ((x i).B.presented.permutation.comp (x i).lateSecond) (z i)) :=
  Rows.Paired.split (fun i => (x i).A.presented.permutation.comp (x i).lateFirst)
    (fun i => (x i).B.presented.permutation.comp (x i).lateSecond)
    z (h.top.degree.add (h.count o)) hz

end Supported
end GI.Quartic.OrdinaryRAM.Regular.Comparison

