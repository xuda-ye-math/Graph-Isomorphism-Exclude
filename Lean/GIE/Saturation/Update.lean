module

public import GIE.Saturation.Access

@[expose] public section

/-! # Counting strict predecessors by a bounded lexicographic comparison -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces

variable {A : ∀ i, Cut (n i)} {c : ∀ i, Palette (n i)} {x y : ∀ i, Fin (n i)}

variable {u v : ∀ i, Fin (n i)}

theorem earlier (h : Probe Γ A t c x y) (a : Probe Γ A t c u v) :
    Truth Γ (fun i => profile (A i) (t i) (c i) (x i,y i) <
      profile (A i) (t i) (c i) (u i,v i)) := by
  let d i := span (n i)
  have b := span_num h.known.order
  let P i k := key (A i) (t i) (c i) (x i) (y i) k
  let Q i k := key (A i) (t i) (c i) (u i) (v i) k
  apply Truth.any b (F := fun i j =>
    (∀ l : Fin (d i), l < j → P i l.val = Q i l.val) ∧ P i j.val < Q i j.val)
  have p := h.lift d
  have q := a.lift d
  have j := Num.finIndex Γ d
  refine Truth.both ?_ (Truth.less (p.read j) (q.read j))
  apply Truth.all (b.liftFin d)
    (F := fun z l => l < z.2 → P z.1 l.val = Q z.1 l.val)
  have e := Truth.less (iy Γ d) (ix Γ d)
  exact e.imp (Truth.num ((p.lift (Arrays.next d)).read (iy Γ d))
    ((q.lift (Arrays.next d)).read (iy Γ d)))

theorem number (h : Probe Γ A t c x y) :
    Num Γ (fun i => next (A i) (t i) (c i) (x i) (y i)) := by
  let m i := n i*n i
  let F (i : α) (j : Fin (m i)) := profile (A i) (t i) (c i) (finProdFinEquiv.symm j) <
    profile (A i) (t i) (c i) (x i,y i)
  have hn := h.known.order
  have a := h.lift m
  have r := Num.finIndex Γ m
  obtain ⟨f,g⟩ := digits (m := fun z : Pos m => n z.1) (n := fun z : Pos m => n z.1) (j := fun z : Pos m => z.2) (hn.liftFin m) r
  have e : Truth (Γ.bindFin m) (fun z => F z.1 z.2) :=
    earlier (n := fun z : Pos m => n z.1) (A := fun z => A z.1) (c := fun z => c z.1)
      (t := fun z => t z.1) (u := fun z => x z.1) (v := fun z => y z.1) (x := fun z => z.2.divNat) (y := fun z => z.2.modNat)
      ⟨a.known,a.old,a.clos,f,g⟩ a
  exact (Truth.count (F := F) (hn.mul hn) e).congr fun i =>
    through (P := F i) (Q := fun w => profile (A i) (t i) (c i) w <
      profile (A i) (t i) (c i) (x i,y i)) (finProdFinEquiv (m := n i) (n := n i)).symm (fun _ => Iff.rfl)

theorem update (a : Cut.Known Γ A) (h : Look Γ c) (ht : Num Γ t) :
    Look Γ (fun i => next (A i) (t i) (c i)) := by
  apply Look.make a.order
  let m := Arrays.next n
  exact number (n := Arrays.next m) (A := fun z => A z.1.1) (c := fun z => c z.1.1)
    (t := fun z => t z.1.1) (x := fun z => z.1.2) (y := Sigma.snd)
    ⟨(a.lift n).lift m,(h.lift n).lift m,((reach_board a h ht).lift n).lift m,ix Γ n,iy Γ n⟩

end GIE.Saturation
