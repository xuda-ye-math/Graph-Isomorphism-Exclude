module

public import GIMachine.First.Atom.General.Paired

@[expose] public section

/-!
# Synchronized lifting from two visible columns

The paired generators need not be the graph of a homomorphism.
Sift the target column first and retain the first component of the
same recovered element. This also computes a mask in the presence
of a nontrivial invisible subgroup.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.RAM.First.Atom.General.Paired

variable {α : Type} {Γ : Context α} (v w : α → View)
    (s : ∀ a, List ((v a).G × (w a).G))
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hs : PermList Γ (fun a => (s a).map fun t => (v a).act t.1))
    (ht : PermList Γ (fun a => (s a).map fun t => (w a).act t.2))

include hn hm hs ht

theorem paired_columns : PermList Γ (fun a => (s a).map (view (v a) (w a)).act) :=
  Pointwise.join_list s (fun a t => (v a).act t.1) (fun a => (view (v a) (w a)).act)
    (fun a t => (w a).act t.2) hn hm hs ht
    (fun a => left (v a) (w a)) (fun a => right (v a) (w a))

theorem paired_lift (y : ∀ a, (w a).G) (hy : Scan.Table Γ (fun a => (w a).act (y a))) :
    Scan.Table Γ (fun a => (v a).act (GI.Paired.lift (v a).D.ρ (w a).D.ρ
      (v a).D.points (w a).D.points (s a) (y a))) := by
  let u := fun a => view (v a) (w a)
  let xs := fun a => (w a).D.points.map (Sum.inr (α := (v a).X))
  let ys := fun a => (v a).D.points.map (Sum.inl (β := (w a).X))
  let g := fun a => ((1 : (v a).G),y a)
  have h := Recover.recover u s xs ys g (hn.add hm) (paired_columns v w s hn hm hs ht)
    (target_points v w hn hm) (source_points v w hn) (query v w y hn hm hy)
  exact Pointwise.left_table (m := fun a => (w a).n) hn h (fun a =>
    left (v a) (w a) (Sift.recover (u a).D.ρ (xs a) (ys a) (s a) (g a)))

end GI.Quartic.Large.Linear.Jobs.ChartRAM

