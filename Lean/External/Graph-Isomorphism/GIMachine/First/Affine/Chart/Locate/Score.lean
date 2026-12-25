module

public import GIMachine.First.Affine.Chart.Locate.Contract

@[expose] public section

/-!
# Finding the least conjugacy class of an element of order three

A rejected order or an oversized orbit receives the common score
one above the cap. Every passing element has exactly the threshold
class size. This lets the candidate list supply a comparison point
without constructing a factorial or the order of the ambient group.
-/

namespace GI.RAM.First.Affine.Chart.Locate

open GI.Alternating GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

variable {G : Type} [Group G] [DecidableEq G] (s : List G) (d : ℕ)

def score (g : G) : ℕ :=
  if g ^ 3 = 1 ∧ g ≠ 1 then
    match bounded (conjugate G) g s (d ^ 3) (d ^ 3) with
    | none => d ^ 3 + 1
    | some l => l.length
  else d ^ 3 + 1

theorem passes (v m : ℕ) (g : G) :
    test s v d m g = true ↔ score s d g ≤ d ^ 3 ∧
      centralSize v 1 * score s d g ≤ 2 * m := by
  rw [test,score]
  split
  · cases he : bounded (conjugate G) g s (d ^ 3) (d ^ 3) with
    | none => simp
    | some l =>
      have h := (bounded_some (conjugate G) g s (d ^ 3)).mp he
      have hl : l.length ≤ d ^ 3 := h.2 ▸ h.1
      simp [hl]
  · simp

variable {d} [Finite G] (hs : listGroup s = ⊤) {v : ℕ} (hv : 9 ≤ v)
    (e : G ≃* Alt v)

include hs hv e

theorem exact_size (g : G) (hg : test s v d (Nat.card G) g = true) :
    centralSize v 1 * score s d g = 2 * Nat.card G := by
  have hc := three_cycle_card (by rw [Nat.card_fin]; omega) (e g)
    (sound s hs hv e g hg)
  rw [Nat.card_fin,← centralizer_card_equiv e g] at hc
  rw [score]
  rw [test] at hg
  split at hg
  · rename_i h
    rw [ite_eq_left h]
    cases he : bounded (conjugate G) g s (d ^ 3) (d ^ 3) with
    | none => rw [he] at hg; contradiction
    | some l =>
      rw [← hc,Nat.mul_assoc,← conjugates s _ g hs he]
  · contradiction

theorem compare (h : G) (hh : test s v d (Nat.card G) h = true) (g : G) :
    test s v d (Nat.card G) g = true ↔ score s d g ≤ score s d h := by
  have bound := ((passes s d _ _ _).mp hh).1
  have pos : 0 < centralSize v 1 := by
    rw [centralSize_one]
    exact Nat.mul_pos (Nat.factorial_pos _) (by decide)
  rw [passes,← exact_size s hs hv e h hh,Nat.mul_le_mul_left_iff pos]
  exact and_iff_right_of_imp fun h => h.trans bound

theorem least (l : List G)
    (hit : ∃ h ∈ l, test s v d (Nat.card G) h = true) (g : G) :
    test s v d (Nat.card G) g = true ↔ ∀ h ∈ l, score s d g ≤ score s d h := by
  constructor
  · intro hg h _
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hh := (compare s hs hv e g hg h).mpr hlt.le
    exact hlt.not_ge ((compare s hs hv e h hh g).mp hg)
  · obtain ⟨h,hl,hh⟩ := hit
    exact fun H => (compare s hs hv e h hh g).mpr (H h hl)

end GI.RAM.First.Affine.Chart.Locate
