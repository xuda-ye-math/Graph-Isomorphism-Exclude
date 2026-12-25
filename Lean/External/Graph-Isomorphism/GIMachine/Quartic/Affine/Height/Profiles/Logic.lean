module

public import GIMachine.Quartic.Affine.Height.Rates.Interface
public import GIMachine.First.Affine.Chart.Letters.Last
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Boolean formulas over a listed faithful action

All tests use the supplied faithful permutation tables. A quantified
test ranges over the given list in its original order, including
the case when the list is empty.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Profile

open Formula Image GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart.Letters

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {g t x y : ∀ a, (v a).G}
    (hn : Num Γ (fun a => (v a).n))

abbrev Seen (Γ : Context α) (v : α → Atom.View) (g : ∀ a, (v a).G) :=
  Scan.Table Γ (fun a => (v a).act (g a))

theorem Seen.pull (h : Seen Γ v g) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Seen Δ (fun z => v (e z)) (fun z => g (e z)) :=
  Word.pull h e r hr

theorem shown_pull (h : Shown Γ v s) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Shown Δ (fun z => v (e z)) (fun z => s (e z)) :=
  Word.pull h e r hr

include hn

theorem product (hx : Seen Γ v x) (hy : Seen Γ v y) :
    Seen Γ v (fun a => x a * y a) := by
  apply Word.congr (Scan.Table.mul hx hy hn)
  intro a
  simp only [map_mul]

theorem inverse (hx : Seen Γ v x) :
    Seen Γ v (fun a => (x a)⁻¹) := by
  apply Word.congr (Scan.Table.inv hx hn)
  intro a
  simp only [map_inv]

theorem equal (hx : Seen Γ v x) (hy : Seen Γ v y) :
    Num Γ (fun a => bit (x a = y a)) := by
  have ht := Scan.Table.mul hx (Scan.Table.inv hy hn) hn
  apply ((PermList.empty (fun a => (v a).n)).member ht hn).congr
  intro a
  rw [show listGroup ([] : List (GI.Faithful.Perm (v a).n)) = ⊥ by simp [listGroup],
    Subgroup.mem_bot,mul_inv_eq_one,(v a).faithful.eq_iff]

theorem commutes (hx : Seen Γ v x) (hy : Seen Γ v y) :
    Num Γ (fun a => bit (x a * y a = y a * x a)) :=
  equal hn (product hn hx hy) (product hn hy hx)

theorem apart (hx : Seen Γ v x) (hy : Seen Γ v y) :
    Num Γ (fun a => bit (Apart (x a) (y a))) :=
  bit_and (commutes hn hx hy) (bit_and (bit_not (equal hn hx hy))
    (bit_not (equal hn hx (inverse hn hy))))

theorem move (hg : Seen Γ v g) (ht : Seen Γ v t) :
    Seen Γ v (fun a => (conjugate (v a).G).act (g a) (t a)) :=
  product hn (product hn (inverse hn ht) hg) ht

variable (hl : Shown Γ v s) (P : ∀ a, (v a).G → Prop)
    (test : ∀ {δ : Type} (Ξ : Context δ) (e : δ → α) (r : Γ.Key → Ξ.Key),
      (∀ j z, Ξ.val (r j) z = Γ.val j (e z)) →
      ∀ z : ∀ t, (v (e t)).G, Seen Ξ (fun t => v (e t)) z →
        Num Ξ (fun t => bit (P (e t) (z t))))
include hl test

theorem allOn : Num Γ (fun a => bit (∀ z ∈ s a, P a z)) := by
  let k a := (s a).length
  have hk := Atom.Probe.count (l := s) (f := fun a => (v a).act) hl
  have ht := Atom.Probe.entries (l := s) (f := fun a => (v a).act) hl hn
  exact every (l := s) (p := P) hk
    (test (Γ.bindFin k) Sigma.fst some (fun _ _ => rfl) (fun z => (s z.1).get z.2) ht)

theorem someOn : Num Γ (fun a => bit (∃ z ∈ s a, P a z)) := by
  have he := allOn hn hl (fun a z => ¬ P a z)
    (fun Ξ e r hr z hz => bit_not (test Ξ e r hr z hz))
  apply (bit_not he).congr
  intro a
  apply congrArg bit
  apply propext
  rw [← not_iff_not,not_not]
  simp only [not_exists,not_and]

end GI.RAM.First.Quartic.Inflation.Affine.Height.Profile
