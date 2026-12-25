module

public import GIMachine.First.Affine.Chart.Letters.Last
public import GIMachine.First.Affine.Chart.Letters.Pairs

@[expose] public section

/-!
# Comparing letter profiles without listing subsets

A profile membership test is a universal condition on the single
conjugacy class. A second pass compares two profiles, optionally moving
the triples in the second pass by a supplied map. For deduplication
that map is the identity.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables.Fixed.Recognition

namespace Frame

variable (F : Frame)

def letters := Last.keep F.point F.pairs

theorem letters_map : F.letters.map F.point = F.z.points :=
  (Last.map F.point F.pairs).trans F.points_map

theorem length : F.letters.length = F.z.points.length := by
  rw [← F.letters_map, List.length_map]

def entry (i : F.z.Index) : F.Pair := F.letters.get (i.cast F.length.symm)

theorem entry_eq (i : F.z.Index) : F.point (F.entry i) = F.z.points.get i := by
  have hi : i.val < (F.letters.map F.point).length := by rw [F.letters_map]; exact i.isLt
  have e := List.getElem_of_eq F.letters_map hi
  rw [List.getElem_map] at e
  exact e

end Frame

namespace Ready

variable {α : Type} {Γ : Context α} {F : α → Frame} {p q : ∀ a, (F a).Pair}

theorem tracks (h : Ready Γ F) (hp : Both Γ F p) {t : ∀ a, (F a).A}
    (ht : Visible Γ F t) : Num Γ (fun a => bit ((F a).tracks (p a) (t a))) := by
  let n := fun a => (F a).cycles.length
  have m := h.liftFin n
  have hc := h.mul (h.mul hp.right hp.left) (h.inv hp.right)
  have b := implies (m.apart h.cycle (Scan.Table.liftFin ht n))
    (implies (m.apart h.cycle (Scan.Table.liftFin hc n))
      (m.apart h.cycle (Scan.Table.liftFin hp.left n)))
  apply (every (l := fun a => (F a).cycles) (p := fun a r =>
    Apart ((F a).π r) ((F a).π (t a)) →
    Apart ((F a).π r) ((F a).π ((p a).2 * (p a).1 * (p a).2⁻¹)) →
    Apart ((F a).π r) ((F a).π (p a).1)) h.length b).congr
  intro a
  rw [(F a).tracks_iff]

theorem test (h : Ready Γ F) (hp : Both Γ F p) (hq : Both Γ F q)
    (v : ∀ a, (F a).A → (F a).A)
    (hv : Visible (Γ.bindFin fun a => (F a).cycles.length) (fun z => F z.1)
      (fun z => v z.1 ((F z.1).cycles.get z.2))) :
    Num Γ (fun a => bit ((F a).test (v a) (p a) (q a))) := by
  let n := fun a => (F a).cycles.length
  have m := h.liftFin n
  exact every (l := fun a => (F a).cycles) (p := fun a t =>
    (F a).tracks (p a) t ↔ (F a).tracks (q a) (v a t)) h.length
    (equivalent (m.tracks (hp.liftFin n) h.cycle) (m.tracks (hq.liftFin n) hv))

theorem equal (h : Ready Γ F) (hp : Both Γ F p) (hq : Both Γ F q) :
    Num Γ (fun a => bit ((F a).point (p a) = (F a).point (q a))) := by
  apply (h.test hp hq (fun _ => id) h.cycle).congr
  intro a
  rw [(F a).equal_iff]

private theorem lastRows {X Y : α → Type} (xs : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (hl : Num Γ (fun a => (xs a).length))
    (he : Num ((Γ.bindFin fun a => (xs a).length).bindFin fun z => (xs z.1).length)
      (fun z => bit (f z.1.1 ((xs z.1.1).get z.1.2) = f z.1.1 ((xs z.1.1).get z.2)))) :
    Num (Γ.bindFin fun a => (xs a).length)
      (fun z => bit (Last.fresh (f z.1) (xs z.1) z.2)) := by
  let n := fun a => (xs a).length
  let Δ := Γ.bindFin n
  let m := fun z : Σ a, Fin (n a) => n z.1
  have less : Num (Δ.bindFin m) (fun z => bit (z.1.2 < z.2)) := by
    apply (((Num.finIndex Γ n).liftFin m).iteLt (Num.finIndex Δ m)
      (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    by_cases lt : z.1.2.val < z.2.val
    · exact (ite_eq_left lt).trans (bit_true (show z.1.2 < z.2 from lt)).symm
    · exact (ite_eq_right lt).trans (bit_false (show ¬z.1.2 < z.2 from lt)).symm
  apply (noneFin (hl.liftFin n)
    (p := fun z j => z.2 < j ∧ f z.1 ((xs z.1).get z.2) =
      f z.1 ((xs z.1).get j)) (bit_and less he)).congr
  intro z
  simp only [Last.fresh, not_and, ne_eq]

theorem fresh (h : Ready Γ F) :
    Num (Γ.bindFin fun a => (F a).pairs.length)
      (fun z => bit (Last.fresh (F z.1).point (F z.1).pairs z.2)) := by
  let n := fun a => (F a).pairs.length
  let m := fun z : Σ a, Fin (n a) => n z.1
  exact lastRows (fun a => (F a).pairs) (fun a => (F a).point) h.pairs.length
    (((h.liftFin n).liftFin m).equal ((h.pairs.entries h).liftFin m)
      ((h.pairs.liftFin n).entries (h.liftFin n)))

theorem letters (h : Ready Γ F) : Rows Γ F (fun a => (F a).letters) :=
  ⟨keep_column (l := fun a => (F a).pairs) (fun a => (F a).point)
    (fun a p => (F a).act p.1) h.size h.pairs.left h.fresh,
   keep_column (l := fun a => (F a).pairs) (fun a => (F a).point)
    (fun a p => (F a).act p.2) h.size h.pairs.right h.fresh⟩

theorem count (h : Ready Γ F) : Num Γ (fun a => (F a).z.points.length) :=
  h.letters.length.congr fun a => (F a).length

theorem entry (h : Ready Γ F) {i : ∀ a, (F a).z.Index} (hi : Num Γ (fun a => (i a).val)) :
    Both Γ F (fun a => (F a).entry (i a)) :=
  h.letters.get h (i := fun a => (i a).cast (F a).length.symm) hi

end Ready

end GI.RAM.First.Affine.Chart.Letters
