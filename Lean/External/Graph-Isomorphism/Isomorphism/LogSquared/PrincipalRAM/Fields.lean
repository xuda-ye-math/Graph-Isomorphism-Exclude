module

public import Isomorphism.LogSquared.PrincipalRAM.Source
public import GIMachine.First.Listed.Pack.Read

@[expose] public section

/-!
# Reading the common suffix of active affine packets

The public size and both permutation degrees are derived from the bit
stream. The two affine records have independent coordinate systems.
The ambient and top columns remain aligned with the leaf generators.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.RAM.Quartic.Aligned

variable {α : Type}

structure Fields (Γ : Formula.Context α) (u : α → Source) : Prop where
  measure : Num Γ (fun i => (u i).x.m)
  frame : Word Γ (fun i => packet (u i).x.F)
  lower : Word Γ (fun i => (u i).q.lower.generatorBits)
  upper : Word Γ (fun i => (u i).q.upper.generatorBits)
  pair : Word Γ (fun i => ((u i).x.j.single (u i).x.hd).pairBits (u i).task.entry.pair)
  entry : Affine.Data Γ (M := fun i => (u i).M) (fun i => Jobs.cover (u i).M)
    (fun i => (u i).task.entry.job)
  leaf : Affine.Data Γ (M := fun i => (u i).N) (fun i => Jobs.cover (u i).N)
    (fun i => (u i).task.leaf.job)
  ambient : PermList Γ (fun i => (u i).N.gens.map
    ((Jobs.cover (u i).M).comp (u i).task.leaf.source.embed))
  top : PermList Γ (fun i => (u i).N.gens.map ((u i).task.top (u i).x.F))

namespace Fields

variable {Γ : Formula.Context α} {u : α → Source}

private theorem perm_degree {n : ℕ} (l : List (Perm n)) (h : l ≠ []) :
    field ((Codec.permutation n).list.put l) 1 = n := by
  cases l with
  | nil => contradiction
  | cons g t =>
    change field (Codec.nat.put (g::t).length ++
      ((Codec.permutation n).put g ++ t.flatMap (Codec.permutation n).put)) (0+1) = _
    rw [field_succ, First.Listed.Pack.perm_degree]

theorem degree (h : Fields Γ u) : Num Γ (fun i => (u i).x.F.degree) := by
  refine (Word.field h.top (Num.const _ 1)).congr (fun i => perm_degree _ ?_)
  simpa only [ne_eq,List.map_eq_nil_iff] using (u i).generators

theorem pull (h : Fields Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Fields Δ (fun z => u (e z)) :=
  ⟨h.measure.pull e r he,h.frame.pull e r he,h.lower.pull e r he,h.upper.pull e r he,
    h.pair.pull e r he,h.entry.pull e r he,h.leaf.pull e r he,
    Word.pull h.ambient e r he,Word.pull h.top e r he⟩

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
