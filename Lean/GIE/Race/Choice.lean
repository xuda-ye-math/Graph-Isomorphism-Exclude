module

public import GIE.Parameters.Program

@[expose] public section

/-! # The least successful price is analysis data, never a program input -/

noncomputable section
namespace GIE.Race

open GI GIE.Machine GIE.Parameters GIE.Anchors
open scoped Classical

abbrev Data := Groups.Input
abbrev axis (u : Data) := u.order + 6
abbrev count (u : Data) := Triples.count (axis u)
abbrev Key (u : Data) := Fin (count u)

variable {u : Data} {s t b k : ℕ}

def threshold (j : Key u) := j.divNat.val
def width (j : Key u) := j.modNat.divNat.val
def length (j : Key u) := j.modNat.modNat.val

def live (u : Data) (s : ℕ) (j : Key u) :=
  score u.order (threshold j) (length j) ≤ s ∧
    Successful u.G u.H (threshold j) (width j) (length j)

def found (u : Data) (s : ℕ) := ∃ j, live u s j

theorem included (h : Successful u.G u.H t b k) : found u (score u.order t k) := by
  have ht : t < axis u := by
    have g : t ≤ max 5 u.order := h.upper
    unfold axis
    omega
  have hb : b < axis u := h.fits.trans_lt ht
  have hk : k < axis u := by
    have g : k ≤ max 1 u.order := h.last
    unfold axis
    omega
  let r : Triples.Site (axis u) := (⟨t,ht⟩,⟨b,hb⟩,⟨k,hk⟩)
  let j : Key u := Triples.address (axis u) r
  have e : (j.divNat,j.modNat.divNat,j.modNat.modNat) = r :=
    (Triples.address (axis u)).symm_apply_apply r
  have x : threshold j = t := congrArg (fun z => z.1.val) e
  have y : width j = b := congrArg (fun z => z.2.1.val) e
  have z : length j = k := congrArg (fun z => z.2.2.val) e
  exact ⟨j,by rw [live,x,y,z]; exact ⟨le_rfl,h⟩⟩

theorem terminates (u : Data) : ∃ s, found u s := ⟨_,included (fallback u.G u.H)⟩

def stop (u : Data) := Nat.find (terminates u)
theorem at_stop (u : Data) : found u (stop u) := Nat.find_spec (terminates u)
theorem before (h : s < stop u) : ¬found u s := Nat.find_min (terminates u) h

def winner (u : Data) := first (at_stop u)
theorem wins (u : Data) : live u (stop u) (winner u) := first_hit (at_stop u)

theorem best (h : Successful u.G u.H t b k) : stop u ≤ score u.order t k :=
  Nat.find_min' (terminates u) (included h)

def chosen (u : Data) : Attempt where
  data := u
  t := threshold (winner u)
  b := width (winner u)
  k := length (winner u)
  valid := (wins u).2.toRange

theorem success (u : Data) : (chosen u).ok := (wins u).2

theorem exact_rank (u : Data) : (chosen u).rank = stop u :=
  le_antisymm (wins u).1 (best (u := u) (success u))

end GIE.Race
