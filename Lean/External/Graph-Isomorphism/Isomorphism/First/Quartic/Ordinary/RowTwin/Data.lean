module

public import Isomorphism.First.Quartic.Ordinary.RowTwin.Joined
public import Isomorphism.First.Quartic.Ordinary.RowBall.Parts
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Input
public import GIReduce.Bound.Ordinary.Enlarge.Twin

@[expose] public section

/-!
# Physical paired input for the first comparison

The two enlarged kernels use different partitions, but the paired
input uses the original owner and row action. The two block projections
of each generator supply both side actions and the common top action.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

namespace Known

theorem numberedRows (h : Known Γ p) :
    PermList Γ (fun i => (p i).x.numbered.gens.map (p i).x.P.rows) := by
  let l := fun i => (p i).x.numbered.gens
  let t := fun i => (l i).length
  let v := fun i => ⇑(p i).v
  apply Atom.Probe.mapTables (l := l) (fun i => (p i).x.P.rows)
    (h.numbered.count.congr fun _ => List.length_map _)
  exact (h.liftFin t).row (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := v) h.numbered h.topDegree)

theorem cells (h : Known Γ p) :
    Word Γ (fun i => (List.ofFn fun a =>
      List.ofFn fun y => decide ((p i).x.P.owner y = a)).flatten) := by
  let k := fun i => (p i).k
  let n := fun z : Σ i, Fin (k i) => (p z.1).n
  apply square h.rows h.marks
  have ho := ((h.liftFin k).liftFin n).owner (fun z => z.2)
    (Num.finIndex (Γ.bindFin k) n)
  apply (sameIndex (i := fun z => (p z.1.1).x.P.owner z.2) (j := fun z => z.1.2)
    ho ((Num.finIndex Γ k).liftFin n)).congr
  intro z
  simp only [decide_eq_true_eq]

variable (A B : ∀ i, (p i).x.Side)
    (hA : Known Γ (fun i => (p i).side (A i)))
    (hB : Known Γ (fun i => (p i).side (B i)))
include hA hB

theorem diagonal (h : Known Γ p) :
    PairData Γ (fun i => (A i).diagonal (B i)) := by
  let l := fun i => ((A i).pairNumbered (B i)).gens
  let x := fun i => (A i).left (B i)
  let y := fun i => (A i).right (B i)
  have hx := firstColumn A B hA hB
  have hy := secondColumn A B hA hB
  have h₁ := project (fun i => (p i).v.comp ((A i).top (B i)))
    (fun i => (A i).point.comp (x i)) l h.topDegree h.marks hx
  have h₂ := project (fun i => (p i).v.comp ((B i).read.comp (y i)))
    (fun i => (B i).point.comp (y i)) l h.topDegree h.marks hy
  have size := h.topDegree.add h.marks
  refine ⟨h.parameter,size.add size,h.topDegree,h.rows,h.marks,?_,h₁.1,h.numbered,?_,?_,h.cells⟩
  · exact pairList (fun i => (A i).E.permutation.comp (x i))
      (fun i => (B i).E.permutation.comp (y i)) l size size hx hy
  · apply Word.congr h.numberedRows
    intro i
    change _ = (Codec.permutation _).list.put
      ((p i).x.numbered.gens.map (RightAction.ofPerm (p i).x.P.rows).toPerm)
    rw [RightAction.toPerm_ofPerm]
  intro r
  by_cases hr : r = 0
  · apply Word.congr h₁.2
    intro i
    simp only [Presented.Side.diagonal,Linked.Paired.B,Presented.Side.twin,
      hr,ite_true,RightAction.toPerm_ofPerm]
    rfl
  apply Word.congr h₂.2
  intro i
  simp only [Presented.Side.diagonal,Linked.Paired.B,Presented.Side.twin,
    hr,ite_false,RightAction.toPerm_ofPerm]
  rfl

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

