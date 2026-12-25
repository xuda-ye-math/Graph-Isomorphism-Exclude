module

public import GIMachine.First.Affine.Chart.Letters.Triples

@[expose] public section

/-!
# Ordered pairs of noncommuting triples

The two entries of each pair are stored in parallel permutation lists.
Both lists use the same filter on the same ordered product. In particular
the output positions still correspond under projection to the quotient.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image Atom GI.Faithful

variable {α : Type} {Γ : Context α} {F : α → Frame}

structure Both (Γ : Context α) (F : α → Frame) (p : ∀ a, (F a).Pair) : Prop where
  left : Visible Γ F (fun a => (p a).1)
  right : Visible Γ F (fun a => (p a).2)

structure Rows (Γ : Context α) (F : α → Frame) (l : ∀ a, List (F a).Pair) : Prop where
  left : PermList Γ (fun a => (l a).map (fun p => (F a).act p.1))
  right : PermList Γ (fun a => (l a).map (fun p => (F a).act p.2))

variable {l : ∀ a, List (F a).Pair}

theorem Both.liftFin {p : ∀ a, (F a).Pair} (hp : Both Γ F p) (n : α → ℕ) :
    Both (Γ.bindFin n) (fun z => F z.1) (fun z => p z.1) :=
  ⟨Scan.Table.liftFin hp.left n, Scan.Table.liftFin hp.right n⟩

theorem Rows.liftFin (r : Rows Γ F l) (n : α → ℕ) :
    Rows (Γ.bindFin n) (fun z => F z.1) (fun z => l z.1) :=
  ⟨r.left.liftFin n, r.right.liftFin n⟩

theorem Rows.length (r : Rows Γ F l) : Num Γ (fun a => (l a).length) :=
  Probe.count (l := l) (f := fun a p => (F a).act p.1) r.left

theorem Rows.get (r : Rows Γ F l) (h : Ready Γ F) {i : ∀ a, Fin (l a).length}
    (hi : Num Γ (fun a => (i a).val)) : Both Γ F (fun a => (l a).get (i a)) :=
  ⟨Probe.get (l := l) (f := fun a p => (F a).act p.1) r.left h.size (i := i) hi,
   Probe.get (l := l) (f := fun a p => (F a).act p.2) r.right h.size (i := i) hi⟩

theorem Rows.entries (r : Rows Γ F l) (h : Ready Γ F) :
    Both (Γ.bindFin fun a => (l a).length) (fun z => F z.1) (fun z => (l z.1).get z.2) :=
  ⟨Probe.entries (l := l) (f := fun a p => (F a).act p.1) r.left h.size,
   Probe.entries (l := l) (f := fun a p => (F a).act p.2) r.right h.size⟩

namespace Ready

theorem length (h : Ready Γ F) : Num Γ (fun a => (F a).cycles.length) :=
  Probe.count (l := fun a => (F a).cycles) (f := fun a => (F a).act) h.triples

theorem cycle (h : Ready Γ F) :
    Visible (Γ.bindFin fun a => (F a).cycles.length) (fun z => F z.1)
      (fun z => (F z.1).cycles.get z.2) :=
  Probe.entries (l := fun a => (F a).cycles) (f := fun a => (F a).act) h.triples h.size

theorem cross_column (h : Ready Γ F) (v : ∀ a, (F a).Pair → Perm (F a).s)
    (hv : Scan.Table ((Γ.bindFin fun a => (F a).cycles.length).bindFin
      (fun z => (F z.1).cycles.length)) (fun w =>
        v w.1.1 ((F w.1.1).cycles.get w.1.2, (F w.1.1).cycles.get w.2))) :
    PermList Γ (fun a => (F a).cross.map (v a)) := by
  let xs := fun a => (F a).cycles
  let m := fun a => (xs a).length
  have g := Probe.mapTables (l := fun z : Σ a, Fin (m a) => xs z.1)
    (fun z y => v z.1 ((xs z.1).get z.2, y)) (h.length.liftFin m) hv
  apply Word.congr (Probe.collect (l := xs)
    (fun a x => (xs a).map (fun y => v a (x,y))) h.length g)
  intro a
  change _ = (Codec.permutation (F a).s).list.put
    (((xs a).flatMap (fun x => (xs a).map (Prod.mk x))).map (v a))
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem cross (h : Ready Γ F) : Rows Γ F (fun a => (F a).cross) :=
  ⟨h.cross_column (fun a p => (F a).act p.1)
      (Scan.Table.liftFin h.cycle (fun z => (F z.1).cycles.length)),
    h.cross_column (fun a p => (F a).act p.2)
      (h.liftFin (fun a => (F a).cycles.length)).cycle⟩

set_option maxHeartbeats 480000 in
theorem filter_column (h : Ready Γ F) (v : ∀ a, (F a).Pair → Perm (F a).s)
    (hv : PermList Γ (fun a => (F a).cross.map (v a))) :
    PermList Γ (fun a => (F a).pairs.map (v a)) := by
  let p := fun a => (F a).cross
  let n := fun a => (p a).length
  have b := h.cross.entries h
  have hk : Num (Γ.bindFin n) (fun z => bit ((F z.1).keep ((p z.1).get z.2) = true)) := by
    apply (bit_not ((h.liftFin n).commutes b.left b.right)).congr
    intro z
    simp only [Frame.keep, decide_eq_true_eq, ne_eq, p]
  have g := Probe.singleIf (p := fun z => (F z.1).keep ((p z.1).get z.2) = true)
    (Probe.entries (l := p) (f := v) hv h.size) hk
  apply Word.congr (Probe.collect (l := p)
    (fun a x => if (F a).keep x then [v a x] else []) h.cross.length g)
  intro a
  simp only [Frame.pairs, Probe.filter_eq, p]

theorem pairs (h : Ready Γ F) : Rows Γ F (fun a => (F a).pairs) :=
  ⟨h.filter_column (fun a p => (F a).act p.1) h.cross.left,
    h.filter_column (fun a p => (F a).act p.2) h.cross.right⟩

end Ready

end GI.RAM.First.Affine.Chart.Letters
