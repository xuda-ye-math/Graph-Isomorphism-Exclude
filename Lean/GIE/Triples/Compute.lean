module

public import GIE.Triples.Access

@[expose] public section

/-! # A polynomial word program for the stable colors -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
variable {A : ∀ i, Cut (n i)} {c : ∀ i, Dye (n i)} {w v : ∀ i, Site (n i)} {j : α → ℕ}

theorem earlier (h : Probe Γ A j c w) (a : Probe Γ A j c v) :
    Truth Γ (fun i => profile (A i) (j i) (c i) (w i) <
      profile (A i) (j i) (c i) (v i)) := by
  let d i := span (n i)
  have b := span_num h.known.order
  let P i k := key (A i) (j i) (c i) (w i) k
  let Q i k := key (A i) (j i) (c i) (v i) k
  apply Truth.any b (F := fun i z =>
    (∀ l : Fin (d i), l < z → P i l.val = Q i l.val) ∧ P i z.val < Q i z.val)
  have p := h.lift d
  have q := a.lift d
  have u := Num.finIndex Γ d
  refine Truth.both ?_ (Truth.less (p.read u) (q.read u))
  apply Truth.all (b.liftFin d)
    (F := fun z l => l < z.2 → P z.1 l.val = Q z.1 l.val)
  have e := Truth.less (iy Γ d) (ix Γ d)
  exact e.imp (Truth.num ((p.lift (Arrays.next d)).read (iy Γ d))
    ((q.lift (Arrays.next d)).read (iy Γ d)))

theorem number (h : Probe Γ A j c w) :
    Num Γ (fun i => refineAt (A i) (j i) (c i) (w i)) := by
  let m i := count (n i)
  let F (i : α) (z : Fin (m i)) := profile (A i) (j i) (c i) ((address (n i)).symm z) <
    profile (A i) (j i) (c i) (w i)
  have a := h.lift m
  have e : Truth (Γ.bindFin m) (fun z => F z.1 z.2) :=
    earlier (n := fun z : Pos m => n z.1) (A := fun z => A z.1) (c := fun z => c z.1)
      (j := fun z => j z.1) (v := fun z => w z.1) (w := fun z => (address (n z.1)).symm z.2)
      ⟨a.known,a.stage,a.look,At.coords h.known.order⟩ a
  exact (Truth.count (F := F) (count_num h.known.order) e).congr fun i =>
    through (P := F i) (Q := fun u => profile (A i) (j i) (c i) u <
      profile (A i) (j i) (c i) (w i)) (address (n i)).symm (fun _ => Iff.rfl)

theorem update (a : Cut.Known Γ A) (t : Num Γ j) (h : Look Γ c) :
    Look Γ (fun i => refineAt (A i) (j i) (c i)) := by
  let m i := count (n i)
  apply View.make (count_num a.order)
  exact (number (n := fun z : Pos m => n z.1) (A := fun z => A z.1) (c := fun z => c z.1)
    (j := fun z => j z.1) (w := fun z => (address (n z.1)).symm z.2)
    ⟨a.lift m,t.liftFin m,h.lift m,At.coords a.order⟩).put

theorem compute (a : Cut.Known Γ A) : Look Γ (fun i => stable (A i)) := by
  let d i := depth (n i)
  have hn := a.order
  have b := count_num hn
  have l : Num Γ d := (b.mul b).congr fun _ => by simp [d,depth,Site,count]
  let v i j := table (series (A i) j)
  have zero : Look Γ (n := n) (fun _ _ => 0) :=
    View.make b (Num.const _ 0).put
  have z : Look Γ (fun i => series (A i) 0) := update a (.const _ 0) zero
  refine Word.iterateFin (v := v) z l ?_
    (extent_num b (width_num hn)) (fun _ _ _ => table_size _ _)
  let w := fun z : Pos d => v z.1 z.2.val
  let Δ := (Γ.bindFin d).adjoin w
  have r : Look Δ (fun z => series (A z.1) z.2.val) := Word.input Δ none
  exact update ((a.lift d).adjoin w) (.const _ 1) r

theorem color {x y : ∀ i, Fin (n i)} (a : Cut.Known Γ A)
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => pairColor (A i) (x i) (y i)) :=
  (compute a).get (n := n) (w := fun i => (x i,y i,y i)) a.order ⟨hx,hy,hy⟩

end GIE.Triples
