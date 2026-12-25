module

public import Isomorphism.LogSquared.FrameRAM.SweepProgram

@[expose] public section

/-! # Reduce a full batch sweep to one strict continuation on its successful inputs -/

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

open Support
variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (c : ∀ i j, (a i).Screen ((a i).batch (l i) (k i) j))

include span in
theorem Entry.viaSweep (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (hk : ∀ i, k i = 4*(a i).z.t)
    (w : Word Γ (fun i => (a i).output (swept (c i))))
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (z : ∀ i, GeneratorCoset (a (e i)).H), (∀ i, swept (c (e i)) = some (z i)) →
      ∀ (K : ∀ i, Subgroup ((a (e i)).ambient (z i))) (s : ∀ i, Seeds (K i)),
      let b := fun i => (a (e i)).tailNode (z i) (K i) (s i)
      Entry Δ b (fun i => l (e i)) → PointsRead Δ b (fun i => ys (e i)) →
      (∀ i, (b i).StrictInput) → Solved Δ b) : Solved Γ a := by
  let W := fun i => (a i).output (swept (c i))
  let Ω := Γ.adjoin W
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  suffices t : Solved Ω a by
    obtain ⟨r,hr,ok⟩ := t
    exact ⟨r,w.letWord hr,ok⟩
  apply (h.pull inc).present (fun i => swept (c i)) (p.pull inc) (Word.input Ω none)
    (fun i => sweep_keeps (c i) _)
  intro z eq b q hs hr nec
  refine b.fromStrict z q (span.pull (e := Subtype.val) ⟨some,fun _ _ => rfl⟩) (fun i => hk i.val) hs hr
    (fun i => sweep_safe (c i.val) (h.full i.val) (hk i.val) (z i) (eq i)) nec ?_
  exact next (e := Subtype.val) ⟨some,fun _ _ => rfl⟩ z eq

end Node

end GI.LogSquared.FrameRAM
end
