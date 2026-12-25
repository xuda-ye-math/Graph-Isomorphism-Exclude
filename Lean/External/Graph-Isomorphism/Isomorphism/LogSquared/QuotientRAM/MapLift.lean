module

public import Isomorphism.LogSquared.QuotientRAM.MapKernel

@[expose] public section

/-! # Recovering point lifts and subgroup preimages with a fixed graph -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Morphism

open GI.RAM.QuarticProjection.Wide

variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}
    (f : ∀ i, Morphism (u i) (v i)) (h : Data f Γ)
include h


theorem point (y : ∀ i, (v i).group)
    (hy : Scan.Table Γ (fun i => (v i).group.subtype (y i))) :
    Scan.Table Γ (fun i => (u i).group.subtype ((f i).lift (y i))) := by
  have ht : Scan.Table Γ (fun i => (view (v i)).act (y i)) := by
    apply Word.congr hy
    intro i
    simp only [action]
    rfl
  have ans := Joint.recover (fun i => view (u i)) (fun i => view (v i))
    (fun i => graphList (u i) (v i) (f i)) h.source.degree h.target.degree (graph f h) y ht
  apply Word.congr ans
  intro i
  simp only [action]
  rfl

theorem expand (l : α → ℕ) :
    Data (fun w : Σ i, Fin (l i) => f w.1) (Γ.bindFin l) :=
  ⟨⟨h.source.degree.liftFin _,h.source.gens.liftFin _,h.source.relations.liftFin _⟩,
    ⟨h.target.degree.liftFin _,h.target.gens.liftFin _,h.target.relations.liftFin _⟩,
    h.images.liftFin _⟩

theorem pull_list (s : ∀ i, List (v i).group)
    (hs : PermList Γ (fun i => (s i).map (v i).group.subtype)) :
    PermList Γ (fun i => ((f i).pull (s i)).map (u i).group.subtype) := by
  let l := fun i => (s i).length
  have entries := Atom.Probe.entries (l := s) (f := fun i => (v i).group.subtype)
    hs h.target.degree
  have points := point (fun w : Σ i, Fin (l i) => f w.1) (expand f h l)
    (fun w => (s w.1).get w.2) entries
  have all := Atom.Probe.mapTables (l := s)
    (fun i y => (u i).group.subtype ((f i).lift y))
    (Atom.Probe.count (l := s) (f := fun i => (v i).group.subtype) hs) points
  apply Word.congr (PermList.append all (kernel_list f h))
  intro i
  simp only [pull,Cover.pullList,GI.Paired.pullList,List.map_append,List.map_map]
  rfl

end Morphism

end GI.LogSquared.QuotientChief
end
