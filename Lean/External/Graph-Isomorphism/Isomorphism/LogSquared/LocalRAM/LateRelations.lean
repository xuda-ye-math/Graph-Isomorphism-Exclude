module

public import Isomorphism.LogSquared.LocalRAM.SelectSide

@[expose] public section

/-!
# Both ordered relation lists of the actual joined comparison

The two calls start with different side generators. Each list is
compressed only after the rows have been concatenated in index order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular

open GI.RAM.First.Quartic.Inflation.Affine.Height GI.Height.Alignment
open GI.RAM.First.Quartic.LabelScheme (bit_forall)

variable {α : Type} {Γ : Context α}

namespace ReadSide

variable {r : α → LateSide} (h : ReadSide Γ r) (o : Operations)
include h o

theorem all : PermList Γ (fun i => ((r i).x.source.allRelations (r i).A).map
    (r i).p.x.permutation) := by
  let n := fun i => (List.finRange (r i).p.k).length
  have g := h.liftFin n
  have hx := Panel.index_value (Γ := Γ) (fun i => (r i).p.k)
  have hl := g.chosen o (fun z => Panel.atIndex z.2) hx
  have he := g.panel.embedded (fun z => Panel.atIndex z.2) hx
    (fun z => (r z.1).chosen (Panel.atIndex z.2)) hl
  exact Word.congr (Panel.collect (fun i a => (((r i).chosen a).map
    ((r i).p.x.P.embedAt a)).map (r i).p.x.permutation) h.panel.rows he)
    fun i => congrArg (Codec.permutation _).list.put (r i).all_eq.symm

theorem relations : PermList Γ (fun i => ((r i).x.source.lateRelations (r i).A).map
    (r i).p.x.permutation) :=
  Word.congr ((h.all o).compressed (h.panel.topDegree.add h.panel.marks)) fun i =>
    congrArg (Codec.permutation _).list.put (r i).reduce_eq.symm

end ReadSide

theorem Visible.expanded {x : α → Row} (v : Visible Γ x) (main : GI.CFSG)
    (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P)) : ExpandedData main Γ x := by
  have base := v.longBasis main scale
  have origin : Observation Γ (fun i => (x i).original true) :=
    ⟨v.source true,v.screen.top,fun i => (v.screen.valid i).2⟩
  have l : ReadSide Γ (fun i => ⟨(x i).original true,(x i).longLeft⟩) := ⟨origin,base.left⟩
  have r : ReadSide Γ (fun i => ⟨(x i).original true,(x i).longRight⟩) := ⟨origin,base.right⟩
  exact ⟨base,l.relations heightOperations,r.relations heightOperations⟩

end Bilateral
end GI.LogSquared.Wide.Wire
end
