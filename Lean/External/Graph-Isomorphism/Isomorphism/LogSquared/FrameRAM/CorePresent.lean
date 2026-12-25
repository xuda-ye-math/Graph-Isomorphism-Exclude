module

public import Isomorphism.LogSquared.FrameRAM.CoreClose

@[expose] public section

/-! # Dispatch the empty candidate before taking the strict residual -/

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

theorem PointsRead.pull (p : PointsRead Γ a ys) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : PointsRead Δ (a ∘ e) (fun i => ys (e i)) := by
  refine ⟨fun i => p.full (e i),p.count.weaken inc,?_⟩
  intro γ Ω f j
  exact p.tests (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

variable (r : ∀ i, Option (GeneratorCoset (a i).H))
local notation "e" => (@Subtype.val α (fun i => r i ≠ none))
local notation "Δ" => (Γ.reindex e)

theorem Entry.present (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (hr : Word Γ (fun i => (a i).output (r i)))
    (nec : ∀ i, (a i).solutions ⊆ answers (r i))
    (next : ∀ c : ∀ i : {i // r i ≠ none}, GeneratorCoset (a (e i)).H,
      (∀ i, r (e i) = some (c i)) →
      Entry Δ (a ∘ e) (fun i => l (e i)) →
      PointsRead Δ (a ∘ e) (fun i => ys (e i)) →
      PermList Δ (fun i => (c i).generators.map (a (e i)).act) →
      Scan.Table Δ (fun i => (a (e i)).act (c i).rep) →
      (∀ i, (a (e i)).solutions ⊆ (c i).solutions) → Solved Δ (a ∘ e)) :
    Solved Γ a := by
  let u := fun i => (a i).act
  apply solvedSplit (P := fun i => r i = none) (Solvable.absent u r hr)
  · refine ⟨fun _ => none,Word.bit _ false,?_⟩
    intro i
    have t := nec i.val
    rw [i.property] at t
    exact Set.Subset.antisymm (Set.empty_subset _) t
  choose c hc using fun i : {i // r i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  have inc : Inclusion Γ Δ e := ⟨id,fun _ _ => rfl⟩
  have t : Word Δ (fun i => Pullback.coset (u (e i)) (c i)) := by
    apply ((Pullback.content u r h.degree hr).reindex e).congr
    intro i
    exact congrArg (Pullback.coset (u (e i))) (by rw [hc i]; rfl)
  obtain ⟨s,w⟩ := Pullback.parts (fun i => u (e i)) c (h.degree.weaken inc) t
  apply next c hc (h.pull inc) (p.pull inc) s w
  intro i
  have b := nec (e i)
  rw [hc i] at b
  exact b

end Node

end GI.LogSquared.FrameRAM
end
