module

public import GIMachine.First.Affine.Chart.Locate.Score
public import GIMachine.First.Affine.Chart.Seed.Prune

@[expose] public section

/-!
# Comparing conjugates and checking the order

A faithful action detects both equality of conjugates and whether
the given element has order three. These tests use only permutation
products, inversion and comparison of table entries.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

variable {α : Type} {Γ : Context α} (v : α → View) (g : ∀ a, (v a).G)

theorem conjugates_match (hn : Num Γ (fun a => (v a).n))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Seed.Matches Γ (fun a => conjugate (v a).G) g (fun a => (v a).act) := by
  intro β Δ e port hp x y hx hy
  have degree := hn.pull e port hp
  have t : Scan.Table Δ (fun b => (v (e b)).act (g (e b))) := Word.pull hg e port hp
  have left := (((hx.inv degree).mul t degree).mul hx degree)
  have right := (((hy.inv degree).mul t degree).mul hy degree)
  apply (bit_isZero (left.distance_num right degree)).congr
  intro b
  apply congrArg bit
  apply propext
  rw [Scan.distance_eq,← (v (e b)).faithful.eq_iff]
  simp only [conjugate,map_inv,map_mul]

theorem order_three (hn : Num Γ (fun a => (v a).n))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Num Γ (fun a => bit (g a ^ 3 = 1 ∧ g a ≠ 1)) := by
  have h := (hg.mul hg hn).mul hg hn
  have hc := bit_isZero (h.distance_num (Scan.Table.identity hn) hn)
  have ht := bit_not (bit_isZero (hg.distance_num (Scan.Table.identity hn) hn))
  apply (bit_and hc ht).congr
  intro a
  simp only [Scan.distance_eq,pow_succ,pow_zero,one_mul,← map_mul,
    map_eq_one_iff _ (v a).faithful]

end GI.RAM.First.Affine.Chart.Locate
