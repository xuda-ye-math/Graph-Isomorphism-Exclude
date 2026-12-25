module

public import GITheory.Group.Geck.Branch
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

@[expose] public section

/-!
# Integer codes for root labels

The label of a root records its pairings against the simple
coroots. Every entry lies between minus three and three. A signed
base-eight encoding therefore preserves the entire label. Simple
reflection subtracts a multiple of one fixed code.
-/

namespace GI.Geck.Code
variable {r : ℕ}

def pack (x : Fin r → ℤ) : ℤ := ∑ i, x i * 8^i.val

def digit (n : ℤ) : ℕ → ℤ
  | 0 => (n+3) % 8 - 3
  | k+1 => digit ((n+3)/8) k

theorem pack_succ (x : Fin (r+1) → ℤ) :
    pack x = x 0 + 8 * pack (fun i : Fin r => x i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ,pow_succ]
    ring

theorem unpack (x : Fin r → ℤ) (h : ∀ i, -3 ≤ x i ∧ x i ≤ 3) (i : Fin r) :
    digit (pack x) i.val = x i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [pack_succ]
    have hx := h 0
    have he (t : ℤ) : x 0 + 8*t + 3 = x 0 + 3 + 8*t := by omega
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,digit,he,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    | succ j =>
      rw [Fin.val_succ,digit,he,Int.add_mul_ediv_left _ _ (by decide),
        Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
      exact ih _ (fun i => h i.succ) j

theorem pack_neg (x : Fin r → ℤ) : pack (fun i => -x i) = -pack x := by
  simp [pack,Finset.sum_neg_distrib]

theorem pack_sub (x y : Fin r → ℤ) (a : ℤ) :
    pack (fun i => x i - a*y i) = pack x - a*pack y := by
  simp [pack,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

end GI.Geck.Code

namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {r : ℕ} (s : Fin r ≃ b.support)
open Code

noncomputable def label (j : ι) : Fin r → ℤ := fun i => P.pairing j (s i)

noncomputable def code (j : ι) : ℤ := pack (fun i => label s j i)

theorem code_simple (i : Fin r) : code s (s i) = pack (fun k => b.cartanMatrix (s i) (s k)) := by
  simp only [code,label,cartan_pairing]

theorem code_neg (j : ι) : code s (P.reflectionPerm j j) = -code s j := by
  simp only [code,label,P.pairing_reflectionPerm_self_left,pack_neg]

variable [Fintype ι] [P.IsReduced]

theorem label_range (j : ι) (i : Fin r) : -3 ≤ label s j i ∧ label s j i ≤ 3 := by
  have he (u v : ι) : P.pairingIn ℤ u v = P.pairing u v := P.algebraMap_pairingIn ℤ u v
  have hh := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j (s i)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,he] at hh
  unfold label
  omega

theorem read_code (j : ι) (i : Fin r) : digit (code s j) i.val = P.pairing j (s i) :=
  unpack _ (label_range s j) i

theorem code_reflect (i : Fin r) (j : ι) :
    code s (P.reflectionPerm (s i) j) =
      code s j - digit (code s j) i.val * code s (s i) := by
  rw [read_code]
  simp only [code,label,pairing_reflect,pack_sub]

theorem code_injective : Function.Injective (code s) := by
  let _ := torsionFree P
  intro j k he
  have ht (i : ι) (hi : i ∈ b.support) : P.pairing j i = P.pairing k i := by
    obtain ⟨a,ha⟩ := s.surjective ⟨i,hi⟩
    have hh := congrArg (fun z => digit z a.val) he
    simpa only [read_code,ha] using hh
  have hall (u : ι) : P.pairing j u = P.pairing k u := by
    refine b.induction_reflect u (p := fun i => P.pairing j i = P.pairing k i) ?_ ht ?_
    · intro i hi
      rw [P.pairing_reflectionPerm_self_right,P.pairing_reflectionPerm_self_right,hi]
    · intro i t hi ht'
      rw [P.pairing_reflectionPerm,P.pairing_reflectionPerm,pairing_reflect,pairing_reflect,
        hi,ht t ht']
  exact (P.pairing_two_two_iff j k).mp
    ⟨(hall k).trans (P.pairing_same k),(hall j).symm.trans (P.pairing_same j)⟩

end GI.Geck
