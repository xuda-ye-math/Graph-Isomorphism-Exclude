module

public import Isomorphism.First.Quartic.Ordinary.RowClass.Window

@[expose] public section

/-!
# The common group of a paired correlation

The ambient subgroup is supplied by an ordered list in the old
expansion. Restricting the numbering to its generated subgroup
preserves the list. The top action on these same entries gives the
numbering of the quotient, even when the top image is proper.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

abbrev common (p : Panel) (C : p.x.Common) : Panel where
  d := p.d
  m := p.s + p.n
  s := p.s
  k := p.k
  n := p.n
  G := C.group
  Q := C.Top
  x := C.presented

theorem source (p : Panel) (C : p.x.Common) :
    C.source.map C.host.action = C.generators.map p.x.permutation := by
  change (Service.liftList C.group C.generators C.generated.le).map
    (p.x.permutation ∘ C.group.subtype) = _
  rw [← List.map_map,Service.liftList_map]

namespace Known

variable (h : Known Γ p)
include h

theorem common (C : ∀ i, (p i).x.Common)
    (hw : PermList Γ (fun i => (C i).generators.map (p i).x.permutation)) :
    Known Γ (fun i => (p i).common (C i)) := by
  have hv : PermList Γ (fun i => (C i).source.map (C i).host.action) :=
    Word.congr hw fun i => congrArg (Codec.permutation _).list.put
      ((p i).source (C i)).symm
  have proj := project (fun i => (C i).numbered.action.comp (C i).projection.top)
    (fun i => (C i).projection.points) (fun i => (C i).source)
    h.topDegree h.marks hv
  refine ⟨h.parameter,h.topDegree.add h.marks,h.topDegree,h.rows,h.marks,hv,proj.1,
    ?_,proj.2,?_,?_⟩
  · apply Word.congr proj.1
    intro i
    change _ = (Codec.permutation _).list.put
      (((C i).source.map (C i).projection.top).map (C i).numbered.action)
    rw [List.map_map]
    rfl
  · intro β Δ e inc
    exact h.ownerAt inc
  intro β Δ e inc g hg
  exact h.rowAt inc (fun j => (g j).val) hg

variable (A B : ∀ i, (p i).x.Side)
    (z : ∀ i, GeneratorCoset ((A i).Product (B i)))

theorem normalized
    (hg : PermList Γ (fun i => (z i).generators.map ((A i).covers (B i)).action)) :
    Known Γ (fun i => (p i).common ((A i).normalized (B i) (z i))) := by
  have size := h.topDegree.add h.marks
  have proj := project
    (fun i => (p i).x.permutation.comp ((A i).leftMap (B i)))
    (fun i => (p i).x.permutation.comp ((A i).rightMap (B i)))
    (fun i => (z i).generators) size size hg
  apply h.common
  apply Word.congr proj.2
  intro i
  simp only [Presented.Side.normalized,List.map_map]
  rfl

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

