module

public import Isomorphism.LogSquared.FrameRAM.OrderedMatrix
public import Isomorphism.LogSquared.FrameRAM.ScreenMeasure

@[expose] public section

/-! # Filter a batch on its live alignments using only smaller ranks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet


variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y}

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap))
    (heavy : ∀ i, (b i).Heavy) (earlier : Earlier Γ b)
include board cuts ready cap heavy earlier

theorem Display.solve (h : Display Γ (b := b) D) (main : CFSG)
    (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    ∃ r : ∀ i, (b i).node.FilterRun (b i).B,
      Word Γ (fun i => (b i).node.output (r i).result.answer) := by
  let T := Σ i, (b i).Hit
  let e := fun q : T => q.1
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  obtain ⟨M,u⟩ := (h.pull inc).populate (p := fun q => p (e q)) (R := fun q => R (e q))
    (board.pull inc) (Model.Cuts.pull (p := p) (l := l) cuts inc)
    (Model.Ready.pull (p := p) (R := R) ready inc)
    (cap.weaken inc) (fun q => heavy (e q)) (earlier.pull inc) Sigma.snd
  let P := fun i (z : (b i).Hit) => (M ⟨i,z⟩).matrix
  let r : ∀ i, (b i).node.FilterRun (b i).B := fun i =>
    ⟨(b i).s,(b i).correct,(b i).reply,l i,D i,fun z => M ⟨i,z⟩,main,
      (R i).meets,n i,hi i⟩
  refine ⟨r,h.screenWord (f := fun i => (R i).meets) main n hn hi P
    (Model.Ready.meets (a := fun i => (b i).node) (p := p) (R := R) ready) ?_⟩
  intro z _ β Δ f j
  exact u (e := fun i => ⟨(f i).val,z (f i)⟩) ⟨j.port,j.value⟩

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
