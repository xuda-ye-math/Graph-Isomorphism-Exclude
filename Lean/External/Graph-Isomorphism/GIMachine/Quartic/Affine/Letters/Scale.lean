module

public import GIReduce.Vector.Affine.Induced.Windows
public import GIReduce.Bound.Quartic.Inflation.Step

@[expose] public section

/-!
# Bounds for the two finite searches at a packed leaf

A chain keeps at most eight times the fixed dimension exponent many
alternating factors. The permutation image therefore fits a fixed
power of the square-exponential scale. The index search uses the
separate bound for the discarded factors.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open GI.Faithful GI.Vector.Affine GI.Quartic GI.Quartic.Inflation

variable {p d a i N : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

def exponent (a i : ℕ) := max ((8*i)^2) (2 * Price.indexPower a i)

theorem factorial (C : M.Chain a (d+2+Nat.clog 2 N)) (h : M.Envelope i N) :
    C.packed.packet.cover.count.factorial ≤ requestScale d ^ ((8*i)^2) := by
  have hl := C.letters (by omega) (M.dimension_le h.card)
  refine (factorial_le_request _).trans ((request_mono hl).trans ?_)
  rw [requestScale, requestScale, mul_pow, Nat.mul_comm ((8*i)^2), pow_mul]

theorem limits (C : M.Chain a (d+2+Nat.clog 2 N)) (hd : 5 ≤ d) (h : M.Envelope i N) :
    C.packed.packet.cover.count.factorial ≤ capacity d i N ^ exponent a i ∧
    C.packed.packet.cover.index ≤ capacity d i N ^ exponent a i := by
  have hp := (request_le_work d).trans (parameter_le i h.large)
  have ho := (request_pos d).trans_le hp
  refine ⟨(factorial C h).trans ((Nat.pow_le_pow_left hp _).trans
    (Nat.pow_le_pow_right ho (le_max_left _ _))), C.index.trans ?_⟩
  have he := (Price.index (a := a) (Inflated.le d N)
    ((show 2 ≤ d by omega).trans (Inflated.le d N)) (Price.module_bound h)).trans
    (Nat.pow_le_pow_left (Short.scaled h.large) _)
  rw [← pow_mul] at he
  rw [Nat.add_right_comm d]
  exact he.trans ((affine_bound hd).trans (Nat.pow_le_pow_right ho (le_max_right _ _)))

end GI.RAM.First.Quartic.Inflation.Affine.Letters
