module

public import GIMachine.First.Atom.General.Paired
public import GIMachine.First.Atom.Pointwise.Fast

@[expose] public section

/-!
# Paired sifting for an arbitrary list of correlated generators

The target points come first. The same numbered list serves both the
representative recovery and the pointwise stabilizer computation.
This also handles additional kernel generators in the target block.
-/

namespace GI.RAM.QuarticProjection.Wide.Joint

open Formula First First.Image First.Atom First.Atom.General.Paired

variable {α : Type} {Γ : Context α} (v w : α → View)
    (s : ∀ a, List ((v a).G × (w a).G))
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hs : PermList Γ (fun a => (s a).map (view (v a) (w a)).act))

include hn hm hs

theorem recover (y : ∀ a, (w a).G) (hy : Scan.Table Γ (fun a => (w a).act (y a))) :
    Scan.Table Γ (fun a => (v a).act (GI.Paired.lift
      (v a).D.ρ (w a).D.ρ (v a).D.points (w a).D.points (s a) (y a))) := by
  let u := fun a => view (v a) (w a)
  let xs := fun a => (w a).D.points.map (Sum.inr (α := (v a).X))
  let ys := fun a => (v a).D.points.map (Sum.inl (β := (w a).X))
  let g := fun a => ((1 : (v a).G),y a)
  have h := Recover.recover u s xs ys g (hn.add hm) hs
    (target_points v w hn hm) (source_points v w hn) (query v w y hn hm hy)
  exact Pointwise.left_table (m := fun a => (w a).n) hn h (fun a =>
    left (v a) (w a) (Sift.recover (u a).D.ρ (xs a) (ys a) (s a) (g a)))

theorem kernel : PermList Γ (fun a => (GI.Paired.kernelList
    (v a).D.ρ (w a).D.ρ (v a).D.points (w a).D.points (s a)).map (v a).act) := by
  let u := fun a => view (v a) (w a)
  let xs := fun a => (w a).D.points.map (Sum.inr (α := (v a).X))
  let ys := fun a => (v a).D.points.map (Sum.inl (β := (w a).X))
  let t := fun a => Sift.fastPointwise (u a).D.ρ (xs a) (ys a) (s a)
  have h := Pointwise.fastPointwise u s xs ys (hn.add hm) hs
    (target_points v w hn hm) (source_points v w hn)
  have h' := Pointwise.left_list (m := fun a => (w a).n) t
    (fun a g => (v a).act g.1) (fun a => (u a).act) hn hm h
    (fun a => left (v a) (w a))
  apply Word.congr h'
  intro a
  dsimp only
  rw [GI.Paired.kernelList,List.map_map]
  rfl

omit hs in
theorem additional (l : ∀ a, List (w a).G)
    (hl : PermList Γ (fun a => (l a).map (w a).act)) :
    PermList Γ (fun a => (productGenerators ([] : List (v a).G) (l a)).map
      (view (v a) (w a)).act) := by
  let n := fun a => (l a).length
  have h := Probe.entries (l := l) (f := fun a => (w a).act) hl hm
  have ht := query (fun z : Σ a, Fin (n a) => v z.1) (fun z => w z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin n) (hm.liftFin n) h
  have u := Probe.mapTables (l := l) (n := fun a => (v a).n+(w a).n)
    (fun a y => (view (v a) (w a)).act (1,y))
    (Probe.count (l := l) (f := fun a => (w a).act) hl) ht
  apply Word.congr u
  intro a
  simp only [productGenerators,List.map_nil,List.nil_append,List.map_map]
  rfl

end GI.RAM.QuarticProjection.Wide.Joint
