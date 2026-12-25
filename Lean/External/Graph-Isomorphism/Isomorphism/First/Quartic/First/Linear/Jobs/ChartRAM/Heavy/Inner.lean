module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Board

@[expose] public section

/-!
# Center lists from an explicit board

Intersect all projection kernels in their physical order, then apply
the subgroup inclusion. The empty intersection uses the same final
generator reduction as a nonempty intersection.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful

variable {α β : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F : ∀ i, BoardAt (v i)} (h : Prepared Γ v F)
    (hn : Num Γ (fun i => (v i).n))


namespace Prepared

include h

theorem reindex (e : β → α) :
    Prepared (Γ.reindex e) (fun z => v (e z)) (fun z => F (e z)) := by
  refine ⟨fun z => h.domain (e z),h.generators.reindex e,⟨h.projections.count.reindex e,?_⟩⟩
  refine h.projections.items.pull (Δ := (Γ.reindex e).bindFin fun z => (F (e z)).factors.maps.length)
    (fun z => ⟨e z.1,z.2⟩) id ?_
  rintro (_|_) _ <;> rfl

include hn in
theorem inner : Shown Γ v (fun i => (F i).inner) := by
  have hx := h.projections.intersection (fun i => (F i).generated) hn h.generators
    (fun _ _ => true) ((Num.const _ 1).congr (fun _ => by simp [bit])) _ h.generators
  have hy := flatten v (fun i => (F i).W) _ hx
  apply Word.congr hy
  intro i
  dsimp only [Atom.View.restrict,Board.inner]
  rw [h.domain]
  erw [show ((F i).factors.maps.filter fun _ => true) = (F i).factors.maps from
    List.filter_eq_self.mpr (fun _ _ => rfl)]
  rfl

end Prepared
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

