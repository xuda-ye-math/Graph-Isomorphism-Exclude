module

public import Isomorphism.LogSquared.DualRAM.Slot

@[expose] public section

/-! # Enumerating all the ordered triples on the complement -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open GI.Vector.Affine.Frame.Chief
open GI.Position.Batches.Mixed

namespace Cut

variable {j : ℕ} (s : Fin (j+1))

abbrev width := j - s.val
abbrev B := firstLetters (Nat.le_of_lt_succ s.isLt)
abbrev X := ↥(B s)ᶜ
abbrev σ := alternatingGroup.ofSubtype (B s)ᶜ

theorem cardB : (B s).card = s.val := firstLetters_card _

theorem cardX : Nat.card (X s) = width s := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_compl,
      Fintype.card_fin,cardB]

def letter : Fin (width s) ≃ X s where
  toFun u := ⟨⟨s.val+u.val,by have h : u.val < j - s.val := u.isLt; omega⟩,
    Finset.mem_compl.mpr (by rw [firstLetters_mem]; simp)⟩
  invFun x := ⟨x.val.val - s.val,by
    have h := Finset.mem_compl.mp x.property
    rw [firstLetters_mem] at h
    unfold width; omega⟩
  left_inv u := by ext; exact Nat.add_sub_cancel_left _ _
  right_inv x := by
    have h := Finset.mem_compl.mp x.property
    rw [firstLetters_mem] at h
    apply Subtype.ext
    exact Fin.ext (Nat.add_sub_of_le (le_of_not_gt h))

theorem turn (x y z : X s) :
    σ s (Roster.cycle x y z) = Roster.cycle x.val y.val z.val := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have hv : x.val ≠ y.val ∧ x.val ≠ z.val ∧ y.val ≠ z.val :=
      ⟨fun e => h.1 (Subtype.ext e),fun e => h.2.1 (Subtype.ext e),
        fun e => h.2.2 (Subtype.ext e)⟩
    rw [Roster.cycle,dite_eq_left h,Roster.cycle,dite_eq_left hv]
    apply Subtype.ext
    change Equiv.Perm.ofSubtype (Equiv.swap x y * Equiv.swap x z) = _
    rw [map_mul,Equiv.Perm.ofSubtype_swap_eq,Equiv.Perm.ofSubtype_swap_eq]
  have hv : ¬ (x.val ≠ y.val ∧ x.val ≠ z.val ∧ y.val ≠ z.val) := by
    simpa only [Ne,Subtype.val_inj] using h
  rw [Roster.cycle,dite_eq_right h,Roster.cycle,dite_eq_right hv,map_one]

abbrev size := width s * (width s * width s)

def triple : Fin (size s) ≃ Triple (X s) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (letter s)
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (letter s) (letter s))))

abbrev total := size s * size s

def test : Fin (total s) ≃ Tests (X s) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (triple s) (triple s))

end Cut

end GI.LogSquared.ShortDual
end
