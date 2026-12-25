module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Single

@[expose] public section

/-!
# Concatenating the chart images in traversal order
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

private theorem insert_map {I G H U : Type} (l : List I) (s : I → List G)
    (f : I → G → H) (g : H → U) :
    l.flatMap (fun i => (s i).map (fun u => g (f i u))) =
      (l.flatMap (fun i => (s i).map (f i))).map g := by
  simp only [List.map_flatMap,List.map_map]
  rfl

theorem mapTables {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {G : α → Type} (l : ∀ a, List (G a))
    (f : ∀ a, G a → Perm (n a)) (g : ∀ a, G a → Perm (m a))
    (hf : PermList Γ (fun a => (l a).map (f a))) (hn : Num Γ n)
    (step : Scan.Table (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2)) →
      Scan.Table (Γ.bindFin (fun a => (l a).length)) (fun z => g z.1 ((l z.1).get z.2))) :
    PermList Γ (fun a => (l a).map (g a)) :=
  Atom.Probe.mapTables (l := l) g (Atom.Probe.count (l := l) (f := f) hf)
    (step (Atom.Probe.entries (l := l) (f := f) hf hn))

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem single_list (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a)))
    (l : ∀ a, List (x a).Fiber) (hl : PermList Γ (fun a => (l a).map (x a).fiberView)) :
    PermList Γ (fun a => (l a).map (fun g => (x a).chart ((x a).lines.single (i a) g))) := by
  let k := fun a => (l a).length
  exact mapTables (n := fun a => (x a).width) (m := fun a => (x a).chartDegree) l
    (fun a g => (x a).fiberView g) (fun a g => (x a).chart ((x a).lines.single (i a) g))
    hl h.parent.support ((h.liftFin k).single (fun j => i j.1) (hi.liftFin k)
      (fun j => (l j.1).get j.2))

theorem insertAll (l : ∀ a, (x a).a.labels → List (x a).Fiber)
    (hl : PermList (Γ.bindFin (fun a => (labels (x a).a).length))
      (fun z => (l z.1 ((labels (x z.1).a).get z.2)).map (x z.1).fiberView)) :
    PermList Γ (fun a =>
      ((x a).lines.insertAll (labels (x a).a) (l a)).map (x a).chart) := by
  let k := fun a => (labels (x a).a).length
  let row := fun a i => (l a i).map (fun g => (x a).chart ((x a).lines.single i g))
  have hi := (Num.finIndex Γ k).congr (fun j => ((x j.1).label_get j.2).symm)
  have one := (h.liftFin k).single_list (fun j => (labels (x j.1).a).get j.2) hi
    (fun j => l j.1 ((labels (x j.1).a).get j.2)) hl
  apply Word.congr (Atom.Probe.collect (l := fun a => labels (x a).a) row h.labelCount one)
  exact fun a => congrArg (Codec.permutation (x a).chartDegree).list.put
    (insert_map (labels (x a).a) (l a) (fun i => (x a).lines.single i) (x a).chart)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
