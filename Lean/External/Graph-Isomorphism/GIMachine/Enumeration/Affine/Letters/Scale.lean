module

public import GIMachine.Quartic.Affine.Letters.Scale
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Bounds for the two finite searches at a packed leaf
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open GI.Faithful GI.Vector.Affine GI.Enumeration GI.Enumeration.Inflation

variable {p d a i N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

theorem scaled_factorial (m d : ℕ) : (m*d).factorial ≤ workScale d ^ (m^2) := by
  cases m with
  | zero => simp
  | succ n =>
    let r := Nat.clog 2 (d+2)
    have hd : d ≤ 2 ^ r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
    have hs : (n+1)*d ≤ 2 ^ ((n+1)*r) := by
      apply (Nat.mul_le_mul (Binary.succ_le_pow n) hd).trans
      rw [← pow_add, Nat.succ_mul]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Scales.mk d).r_pos) _)
    apply (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hs _).trans ?_)
    change (2 ^ ((n+1)*r)) ^ ((n+1)*d) ≤ (2 ^ (d*r)) ^ ((n+1)^2)
    rw [← pow_mul, ← pow_mul]
    exact le_of_eq (congrArg (fun e : ℕ => (2:ℕ)^e) (by ring))

theorem enumerationFactorial (C : M.Chain a (d+2+Nat.clog 2 N)) (h : M.Envelope i N) :
    C.packed.packet.cover.count.factorial ≤ workScale d ^ ((8*i)^2) := by
  have hl := C.letters (by omega) (M.dimension_le h.card)
  exact (Nat.factorial_le hl).trans (scaled_factorial _ _)

theorem enumerationLimits (C : M.Chain a (d+2+Nat.clog 2 N)) (hd : 5 ≤ d) (h : M.Envelope i N) :
    C.packed.packet.cover.count.factorial ≤ capacity d i N ^ exponent a i ∧
    C.packed.packet.cover.index ≤ capacity d i N ^ exponent a i := by
  have hp := parameter_le (d := d) i h.large
  have ho := (work_pos d).trans_le hp
  refine ⟨(enumerationFactorial C h).trans ((Nat.pow_le_pow_left hp _).trans
    (Nat.pow_le_pow_right ho (le_max_left _ _))), C.index.trans ?_⟩
  have he := (Price.index (a := a) (Inflated.le d N)
    ((show 2 ≤ d by omega).trans (Inflated.le d N)) (Price.module_bound h)).trans
    (Nat.pow_le_pow_left (Short.scaled h.large) _)
  rw [← pow_mul] at he
  rw [Nat.add_right_comm d]
  exact he.trans ((affine_bound hd).trans (Nat.pow_le_pow_right ho (le_max_right _ _)))

end GI.RAM.First.Quartic.Inflation.Affine.Letters
