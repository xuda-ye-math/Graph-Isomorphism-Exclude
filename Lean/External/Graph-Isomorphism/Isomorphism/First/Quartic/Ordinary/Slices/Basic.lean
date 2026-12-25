module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Select

@[expose] public section

/-!
# Reusing the normal-interval formulas on a one-coordinate question

The ordinary cover is the cover of its singleton top question. Every
list uses the same inclusion into the ambient permutation group, so
the interval search can consume the original words without decoding
or sorting their generators.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful

variable {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}

theorem visible (hb : At Γ x B) :
    First.Quartic.Inflation.Plan.Given Γ (J := fun i => (x i).t.J) B := hb

theorem ofList (hx : Given Γ x phase) (K : ∀ i, Subgroup (x i).t.J.cover.group)
    [∀ i, (K i).Normal] (l : ∀ i, List (x i).t.J.cover.group)
    (hl : ∀ i, listGroup (l i) = K i)
    (hw : First.Image.PermList Γ (fun i => (l i).map (x i).t.J.cover.group.subtype)) :
    At Γ x (fun i => Layer.Slice.ofList (x i).t.J (K i) (l i) (hl i)) := by
  apply Word.congr (hw.compressed hx.n)
  intro i
  exact congrArg (Codec.permutation _).list.put (First.Quartic.Inflation.Plan.reduce_map (x i).t.J (l i)).symm

theorem solvable (hd : First.Quartic.Inflation.Plan.Data Γ (fun i => (x i).t.J))
    (hb : At Γ x B) (hu : At Γ x U) :
    Num Γ (fun i => First.Image.bit (Layer.SolvableSection (B i).group (U i).group)) := by
  apply (hd.included (hd.cut (visible hb) (visible hu)) (visible hb)).congr
  intro i
  exact congrArg First.Image.bit (propext ((B i).cut_iff (U i)))

end GI.Quartic.Large.Linear.Engine.Slices
