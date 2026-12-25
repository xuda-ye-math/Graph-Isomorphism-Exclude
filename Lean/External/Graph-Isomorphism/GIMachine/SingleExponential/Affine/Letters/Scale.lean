module

public import GIMachine.Quartic.Affine.Letters.Scale
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# The two costs at a packed principal leaf

The total retained degree is at most `8*i*d`. Each image solver
takes a single-exponential allowance in that degree. The transversal
of the discarded factors uses the separate residual index estimate.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open GI.Faithful GI.Vector.Affine GI.SingleExponential GI.SingleExponential.Inflation

variable {p d a i N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

def singleExponentialPower (a i : ℕ) := max (8*i) (Price.indexPower a i)

theorem retained (C : M.Chain a (d+2+Nat.clog 2 N)) (h : M.Envelope i N) :
    2^C.packed.packet.cover.count ≤ workScale d ^ (8*i) := by
  have hl := C.letters (by omega) (M.dimension_le h.card)
  change 2^C.packed.packet.cover.count ≤ (2^d)^(8*i)
  rw [← pow_mul, Nat.mul_comm d]
  exact Nat.pow_le_pow_right (by decide) hl

theorem singleExponentialLimits (C : M.Chain a (d+2+Nat.clog 2 N))
    (hd : 5 ≤ d) (h : M.Envelope i N) :
    2^C.packed.packet.cover.count ≤ capacity d i N ^ singleExponentialPower a i ∧
    C.packed.packet.cover.index ≤ capacity d i N ^ singleExponentialPower a i := by
  have hp := parameter_le (d := d) i h.large
  have ho := (work_pos d).trans_le hp
  refine ⟨(retained C h).trans ((Nat.pow_le_pow_left hp _).trans
    (Nat.pow_le_pow_right ho (le_max_left _ _))), C.index.trans ?_⟩
  have he := Price.index (a := a) (Inflated.le d N)
    ((show 2 ≤ d by omega).trans (Inflated.le d N)) (Price.module_bound h)
  rw [Nat.add_right_comm d]
  exact he.trans ((Nat.pow_le_pow_left (GI.SingleExponential.Inflation.single_bound h.large) _).trans
    (Nat.pow_le_pow_right ho (le_max_right _ _)))

end GI.RAM.First.Quartic.Inflation.Affine.Letters
