module

public import GIReduce.Vector.Affine.Cuts.Charge

@[expose] public section

/-!
# Affine input sizes independent of any small-dimension promise

The degree, coordinates and original generators have one fixed size
bound through all cuts. The selector charge is independent of the
dimension exponent. Only an actual call to the small affine solver
tests the logarithm of the module order against that exponent.
-/

namespace GI.Vector.Affine.Frame

open GI.Faithful GI.Faithful.Inflated GI.Tables

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure Bounds (N : Frame.{0,0} p P d) (s : ℕ) : Prop where
  large : 16 ≤ s
  characteristic : p ≤ d
  degree : Fintype.card P ≤ s^6
  width : N.width ≤ s^6
  points : N.points.length ≤ s^6
  gens : N.gens.length ≤ s^12

def bits (N : Frame.{0,0} p P d) := Nat.clog 2 (p ^ N.dimension)

theorem bits_eq (N : Frame.{0,0} p P d) : N.bits = Nat.clog 2 (Nat.card N.V) := by
  rw [bits,dimension_eq,Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]

namespace Bounds

variable (h : N.Bounds s)
include h

theorem toEnvelope (hs : N.bits ≤ (d+2+Nat.clog 2 s)^k) : N.Envelope k s :=
  ⟨h.large,h.characteristic,(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (N.bits_eq ▸ hs),h.degree,h.width,h.points,h.gens⟩

theorem fits (hs : N.bits ≤ (d+2+Nat.clog 2 s)^k) : AffineInput N k (s^2) :=
  (h.toEnvelope hs).fits

theorem dimension : N.dimension ≤ s^6 := N.dimension_le_width.trans h.width

theorem charge : N.cutCharge ≤ projectedCap d s ^ 40 := by
  apply N.charge_le (k := N.bits)
  apply h.toEnvelope
  exact (Nat.le_succ _).trans ((Binary.succ_le_pow _).trans
    (Nat.pow_le_pow_left (by omega) _))

theorem upper (C : N.Cut) : C.upper.Bounds s :=
  ⟨h.large,h.characteristic,h.degree,C.upper_width.le.trans h.width,h.points,h.gens⟩

theorem lower (C : N.Cut) (l : List N.G)
    (hl : l.length ≤ Nat.card P * Nat.card P) : (C.lower.restrict l).Bounds s := by
  refine ⟨h.large,h.characteristic,h.degree,C.lower_width.trans h.width,h.points,?_⟩
  rw [Nat.card_eq_fintype_card,← sq] at hl
  change (GI.FiniteAlgebra.Transport.asMembers (listGroup l) l rfl).length ≤ s^12
  rw [GI.FiniteAlgebra.Transport.asMembers,List.length_map,List.length_attach]
  exact hl.trans ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm)

end Bounds
end GI.Vector.Affine.Frame
