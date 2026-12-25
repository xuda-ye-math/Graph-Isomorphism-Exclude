module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrderWalk

@[expose] public section

/-! # Compute each stabilizer transversal in the original domain order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace Presentation
open Atom GI.Service.Domain.Ordered
variable (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    (u : ∀ a, (v a).G)

theorem entry (y : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    Scan.Table Γ (fun a => (v a).act (pick (v a).D (s a) (x a) (y a))) := by
  have one : Scan.Table Γ (fun a => (v a).act 1) :=
    Word.congr (Scan.Table.identity hn) fun a => by simp only [map_one]
  have h := search v s x (fun _ => 1) y hn hs hx one hy
  have r := Probe.defaultOne v _ hn h
  refine minimum v (fun a => (v a).D.pointwise [x a] (s a)) _ hn ?_ r
  apply Pointwise.fastPointwise v s (fun a => [x a]) (fun a => (v a).D.points) hn hs _
    (Pointwise.all_points v hn)
  apply ((Num.const Γ 1).put.append hx.put).congr
  intro a
  change _ = Codec.nat.put 1 ++ (Codec.nat.put ((v a).e (x a)).val ++ [])
  rw [List.append_nil]

theorem block (i : ∀ a, Fin (v a).D.points.length) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (row (v a).D (s a) (i a)).map (v a).act) := by
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  let b := fun z : Σ a, Fin (k a) => v z.1
  let p := fun a => pick (v a).D (level (v a).D (s a) (i a)) ((l a).get (i a))
  have h := Pointwise.all_points v hn
  have x := Pointwise.get_num v l i h hi
  have y := Pointwise.get_num b (fun z => l z.1) Sigma.snd (h.liftFin k) (Num.finIndex Γ k)
  have fix := stabilize v s (fun a => (i a).val) hn hs hi
  have hp := entry b _ _ _ (hn.liftFin k) (fix.liftFin k) (x.liftFin k) y
  apply Word.congr (Probe.mapTables (l := l) (fun a y => (v a).act (p a y))
    (Probe.points_length v hn) hp)
  intro a
  simp only [row,List.map_map]
  rfl

theorem generators (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    PermList Γ (fun a => ((v a).D.reduce (table (v a).D (s a))).map (v a).act) := by
  apply Probe.short v _ hn
  let l := fun a => List.finRange (v a).D.points.length
  let k := fun a => (l a).length
  let b := fun z : Σ a, Fin (k a) => v z.1
  let i := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  have hi : Num (Γ.bindFin k) (fun z => (i z).val) :=
    (Num.finIndex Γ k).congr fun z => by simp only [i,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hr := block b _ i (hn.liftFin k) (hs.liftFin k) hi
  apply Word.congr (Probe.collect (l := l)
    (fun a j => (row (v a).D (s a) j).map (v a).act)
    ((Probe.points_length v hn).congr fun _ => List.length_finRange.symm) hr)
  intro a
  simp only [table,List.map_flatMap]
  rfl

end Presentation

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
