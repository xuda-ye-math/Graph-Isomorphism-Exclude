module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Merge

@[expose] public section

/-!
# All selected row and column pairs in a prime evaluation test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

theorem entries (op : UnitRAM.Serves) (budget : Budget) (join : Joined)
    (h : Prime.Visible Γ x) (r : Rates Γ x) (hf : ∀ i, Span.Faithful (x i)) :
    Local.Entries Γ (fun i => (x i).a) Address.mail := by
  refine ⟨h.display.cover.count,?_⟩
  intro β Δ e k he i j hi hj
  let b : β → Batch := fun w => ⟨x (e w),i w⟩
  have v := h.pull e k he
  have s : Surface Δ b := ⟨v,Rates.pull r e k he,v.display.atRow i hi⟩
  have t := v.display.atRow j hj
  exact ⟨s.collect (fun w => hf (e w)) j t op budget,
    s.result (fun w => hf (e w)) j t op budget join⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

