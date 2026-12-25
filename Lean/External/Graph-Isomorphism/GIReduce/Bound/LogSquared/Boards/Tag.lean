module

public import GIReduce.Bound.LogSquared.Boards.Slots

@[expose] public section

/-!
# Finding a short tag on a regular board alphabet
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (x : Slot F) (h : letters (Atom x) < 9)

omit [DecidableEq X] [DecidableEq B]
def number (h : letters (Atom x) < 9) :=
  Numbering.number _ _ ((F x.1).atom_generated x.2) ((alpha x).small_card h).symm

def table := Numbering.elements ((F x.1).atomGens x.2) (alpha x).points.length

include h in
theorem full (z : Atom x) : z ∈ table x :=
  Numbering.complete _ _ ((F x.1).atom_generated x.2) ((alpha x).small_card h).symm z

def tag (h : letters (Atom x) < 9) :=
  ShortClass.choose (table x) (Joint.Sparse.marker (number x h)) (table x)

theorem nontrivial : tag x h ≠ 1 :=
  ShortClass.valid _ (Joint.Sparse.nontrivial (number x h)) _

variable {d : ℕ} (hd : EmbedsSym d (Atom x))
include hd

theorem small (main : GI.CFSG) :
    (ShortClass.orbit (tag x h)).ncard ≤ d ^ ShortClass.degreePower :=
  ShortClass.selected (table x) main (hd) (full x h) _

theorem letters_bound (hl : 9 ≤ letters (Atom x)) : letters (Atom x) ≤ d+2 := by
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters (Atom x))).2
  have ht : 2 * Nat.card (Atom x) = (letters (Atom x)).factorial := by
    simpa only [Fintype.card_fin] using GI.Tables.Fixed.Recognition.model_card
      (show 5 ≤ Fintype.card (Fin (letters (Atom x))) by rw [Fintype.card_fin]; omega) e
  obtain ⟨q,hq⟩ := hd
  have hk := Nat.card_le_card_of_injective _ hq
  rw [Nat.card_perm,Nat.card_fin] at hk
  by_contra! hn
  have hs := (Nat.factorial_lt (by omega : 0 < d+2)).mpr hn
  have hu : 2 * d.factorial ≤ (d+2).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_succ _))
  omega

end GI.LogSquared.Boards
end
