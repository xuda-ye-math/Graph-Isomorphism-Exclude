module

public import GIReduce.LogSquared.Tables.BoundedPower
public import GIReduce.LogSquared.Tables.Splice

@[expose] public section

/-!
# Charging a split in the special linear group

The shear parameters are distinct modulo the parabolic stabilizing
the first summand. This gives the full exponent a times b with no
loss for determinants or scalar matrices.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}
abbrev Space (a b : ℕ) := Fin a ⊕ Fin b
abbrev Special (F : Type) [Field F] (a b : ℕ) := SpecialLinearGroup (Space a b) F

def preserves (g : Special F a b) : Prop := ∀ i j, g.val (.inl i) (.inr j) = 0

theorem preserves_mul {g h : Special F a b} (hg : preserves g) (hh : preserves h) :
    preserves (g*h) := by
  intro i j
  change (g.val * h.val) _ _ = _
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro (k|k) _
  · rw [hh k j,mul_zero]
  rw [hg i k,zero_mul]

def parabolic (F : Type) [Field F] (a b : ℕ) : Subgroup (Special F a b) where
  carrier := {g | preserves g ∧ preserves g⁻¹}
  one_mem' := by
    rw [Set.mem_ofPred_eq,inv_one,and_self]
    intro i j
    change (1 : Matrix (Space a b) (Space a b) F) _ _ = _
    simp
  mul_mem' := by
    intro g h hg hh
    exact ⟨preserves_mul hg.1 hh.1,by rw [_root_.mul_inv_rev]; exact preserves_mul hh.2 hg.2⟩
  inv_mem' := fun {_} hg => ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

def slide (A : Matrix (Fin a) (Fin b) F) : Special F a b :=
  ⟨fromBlocks 1 A 0 1,by rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]⟩

theorem slide_add (A C : Matrix (Fin a) (Fin b) F) :
    slide (A+C) = slide A * slide C := by
  apply Subtype.ext
  change fromBlocks 1 (A+C) 0 1 = fromBlocks 1 A 0 1 * fromBlocks 1 C 0 1
  simp [fromBlocks_multiply,add_comm]

theorem distinct_slides :
    Function.Injective (fun A : Matrix (Fin a) (Fin b) F =>
      QuotientGroup.mk (s := parabolic F a b) (slide A)) := by
  intro A C he
  have h : (slide A)⁻¹ * slide C ∈ parabolic F a b := QuotientGroup.eq.mp he
  have hm : slide (C-A) = (slide A)⁻¹ * slide C := by
    rw [eq_inv_mul_iff_mul_eq,← slide_add,add_sub_cancel]
  rw [← hm] at h
  have hz : C-A = 0 := by
    ext i j
    exact h.1 i j
  exact (sub_eq_zero.mp hz).symm

theorem lower [Finite F] :
    Nat.card F ^ (a*b) ≤ (parabolic F a b).index := by
  have h := Nat.card_le_card_of_injective _ (distinct_slides (F := F) (a := a) (b := b))
  rwa [Matrix.card_matrix,Nat.card_fin,Nat.card_fin,Nat.mul_comm b a,← Subgroup.index_eq_card] at h

end GI.LogSquared.Star.Linear
