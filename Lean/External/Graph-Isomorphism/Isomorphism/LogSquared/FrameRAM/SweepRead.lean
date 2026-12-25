module

public import Isomorphism.LogSquared.FrameRAM.SweepData
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Run a row on the current subgroup and translate back without a coset intersection -/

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
variable {a : α → Node}

open GI.RAM.ShortRead
variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    (B : ∀ i, Finset (a i).v.P.I)
    (f : ∀ i (c : GeneratorCoset (a i).H), ((a i).current c).Filtered (B i))
    (r : ∀ i, (a i).Answer)
local notation "e" => (@Subtype.val α (fun i => r i ≠ none))
local notation "Δ" => (Γ.reindex e)

theorem Entry.readScreen (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (hr : Word Γ (fun i => (a i).output (r i)))
    (op : ∀ c : ∀ i : {i // r i ≠ none}, GeneratorCoset (a (e i)).H,
      (∀ i, r (e i) = some (c i)) →
      let b := fun i => (a (e i)).current (c i)
      Entry Δ b (fun i => l (e i)) → PointsRead Δ b (fun i => ys (e i)) →
      Word Δ (fun i => (b i).output (f (e i) (c i)).answer)) :
    Word Γ (fun i => (a i).output ((a i).refineAt (B i) (f i) (r i))) := by
  let u := fun i => (a i).act
  apply cases_word (P := fun i => r i = none) (Solvable.absent u r hr)
  · apply (Word.bit _ false).congr
    intro i
    rw [i.property]
    rfl
  choose c hc using fun i : {i // r i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  have inc : Inclusion Γ Δ e := ⟨id,fun _ _ => rfl⟩
  have t : Word Δ (fun i => Pullback.coset (u (e i)) (c i)) := by
    apply ((Pullback.content u r h.degree hr).reindex e).congr
    intro i
    exact congrArg (Pullback.coset (u (e i))) (by rw [hc i]; rfl)
  obtain ⟨s,w⟩ := Pullback.parts (fun i => u (e i)) c (h.degree.weaken inc) t
  have q := op c hc ((h.pull inc).onCurrent c w s) ((p.pull inc).onCurrent c)
  apply (sharedShift (fun i => u (e i))
    (fun i => ((a (e i)).ambient (c i)).subtype) (fun i => (c i).rep)
    (fun i => (f (e i) (c i)).answer) (h.degree.weaken inc) w q).congr
  intro i
  rw [hc i]
  rfl

end Node

end GI.LogSquared.FrameRAM
end
