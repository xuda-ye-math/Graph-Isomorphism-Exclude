module

public import GIReduce.Bound.Height.Rows.Bounds
public import GIReduce.Table.Fixed.Joint.Sparse
public import GITheory.LogSquared.ShortClass.Select

@[expose] public section

/-!
# A short tag on a regular alphabet

The mark list is used during preprocessing only. On a regular
alphabet its length is the order of the factor and permits a
numbering. No such enumeration is made on natural letters.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

variable (x : F.Axis) (h : letters (F.Atom x) < 9)

def number (h : letters (F.Atom x) < 9) :=
  Numbering.number _ _ (F.atom_generated x) ((F.alphabet x).small_card h).symm

def table := Numbering.elements (F.atomGens x) (F.alphabet x).points.length

include h in
theorem full (z : F.Atom x) : z ∈ table F x :=
  Numbering.complete _ _ (F.atom_generated x) ((F.alphabet x).small_card h).symm z

def tag (h : letters (F.Atom x) < 9) :=
  ShortClass.choose (table F x) (Joint.Sparse.marker (number F x h)) (table F x)

theorem nontrivial : tag F x h ≠ 1 :=
  ShortClass.valid _ (Joint.Sparse.nontrivial (number F x h)) _

theorem small (main : GI.CFSG) :
    (ShortClass.orbit (tag F x h)).ncard ≤ d ^ ShortClass.degreePower :=
  ShortClass.selected (table F x) main (F.atom_embeds x) (full F x h) _

theorem letters_bound (hl : 9 ≤ letters (F.Atom x)) : letters (F.Atom x) ≤ d+2 := by
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters (F.Atom x))).2
  have ht : 2 * Nat.card (F.Atom x) = (letters (F.Atom x)).factorial := by
    simpa only [Fintype.card_fin] using GI.Tables.Fixed.Recognition.model_card
      (show 5 ≤ Fintype.card (Fin (letters (F.Atom x))) by rw [Fintype.card_fin]; omega) e
  obtain ⟨q,hq⟩ := F.atom_embeds x
  have hk := Nat.card_le_card_of_injective _ hq
  rw [Nat.card_perm,Nat.card_fin] at hk
  by_contra! hn
  have hs := (Nat.factorial_lt (by omega : 0 < d+2)).mpr hn
  have hu : 2 * d.factorial ≤ (d+2).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_succ _))
  omega

end GI.LogSquared.Marks
end
