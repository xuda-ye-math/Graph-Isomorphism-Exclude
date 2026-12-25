module

public import Isomorphism.LogSquared.FrameRAM.SweepRank
public import Isomorphism.LogSquared.FrameRAM.ScreenMeasure
public import Isomorphism.LogSquared.FrameRAM.SweepRead
public import Isomorphism.LogSquared.FrameRAM.SweepProgram

@[expose] public section

/-! # One stored transition suffices for every running coset of a sweep -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {D : ∀ i, (a i).Book (l i)} {p : ∀ i, (a i).Model} {R : ∀ i, Model.Room (p i)}


abbrev Filters (v : Node) (s : List v.v.P.I) (k : ℕ) :=
  ∀ j : Fin (words s.length k).length, ∀ c : GeneratorCoset v.H,
    (v.current c).FilterRun (v.batch s k j)

def FilterRead (Γ : Formula.Context α) (k : α → ℕ) (f : ∀ i, (a i).Filters (l i) (k i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (words (l (e i)).length (k (e i))).length) (c : ∀ i, GeneratorCoset (a (e i)).H),
      Num Δ (fun i => (j i).val) → Word Δ (fun i => (a (e i)).output (some (c i))) →
      Word Δ (fun i => ((a (e i)).current (c i)).output (f (e i) (j i) (c i)).result.answer)

abbrev screens {v : Node} {s : List v.v.P.I} {k : ℕ} (g : v.Filters s k)
    (j : Fin (words s.length k).length) := v.screen (v.batch s k j) (fun c => (g j c).result)

theorem Entry.filterSweep (h : Entry Γ a l) (p : PointsRead Γ a ys)
    {k : α → ℕ} (span : SpanRead Γ a l k) (f : ∀ i, (a i).Filters (l i) (k i)) (hf : FilterRead Γ (a := a) (l := l) k f) :
    Word Γ (fun i => (a i).output (swept (screens (f i)))) := by
  apply h.sweepWord span (fun i => screens (f i))
  intro β Δ e inc j hj _ r hr _
  apply (h.pull inc).readScreen (fun i => (a (e i)).batch (l (e i)) (k (e i)) (j i))
    (fun i c => (f (e i) (j i) c).result) r (p.pull inc) hr
  intro c hc _ _ _
  let u := @Subtype.val β (fun i => r i ≠ none)
  have sub : Inclusion Γ (Δ.reindex u) (e ∘ u) := ⟨inc.port,fun k i => inc.value k (u i)⟩
  exact hf sub (fun i => j (u i)) c (hj.reindex u)
    ((hr.reindex u).congr fun i => congrArg (a (e (u i))).output (hc i))

end Node

end GI.LogSquared.FrameRAM
end
