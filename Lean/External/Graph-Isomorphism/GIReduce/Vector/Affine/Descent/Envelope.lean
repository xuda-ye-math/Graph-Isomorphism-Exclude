module

public import GIReduce.Vector.Affine.Descent.Residual
public import GIReduce.Bound.Inflation.Affine

@[expose] public section

/-!
# A size invariant for every cut

Each recursive input uses exactly the original permutation domain and
at most the original coordinate width. The first restricted generator
list can have quadratic size in the domain. We reserve this amount at
the start, without squaring the ambient size again at each level.
-/

namespace GI.Vector.Affine.Frame

open GI.Faithful.Inflated

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure Envelope (N : Frame.{0,0} p P d) (k s : ℕ) : Prop where
  large : 16 ≤ s
  characteristic : p ≤ d
  card : Nat.card N.V ≤ 2^((d+2+Nat.clog 2 s)^k)
  degree : Fintype.card P ≤ s^6
  width : N.width ≤ s^6
  points : N.points.length ≤ s^6
  gens : N.gens.length ≤ s^12

namespace Envelope

theorem initial (h : AffineInput N k s) : N.Envelope k s := by
  obtain ⟨hl,hp,hc,hd,hw,ht,hg⟩ := h
  exact ⟨hl,hp,hc,hd,hw,ht,hg.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

variable (h : N.Envelope k s)
include h

theorem fits : AffineInput N k (s^2) := by
  have hs : s ≤ s^2 := Nat.le_self_pow (by decide) _
  refine ⟨h.large.trans hs,h.characteristic,?_,h.degree.trans (Nat.pow_le_pow_left hs 6),
    h.width.trans (Nat.pow_le_pow_left hs 6),h.points.trans (Nat.pow_le_pow_left hs 6),?_⟩
  · exact h.card.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.clog_mono_right 2 hs) _) _))
  · rw [← pow_mul]
    exact h.gens

theorem upper (C : N.Cut) : C.upper.Envelope k s :=
  ⟨h.large,h.characteristic,C.upper_card.trans h.card,h.degree,C.upper_width.le.trans h.width,
    h.points,h.gens⟩

theorem lower (C : N.Cut) (l : List N.G)
    (hl : l.length ≤ Nat.card P * Nat.card P) : (C.lower.restrict l).Envelope k s := by
  refine ⟨h.large,h.characteristic,C.lower_card.trans h.card,h.degree,C.lower_width.trans h.width,
    h.points,?_⟩
  rw [Nat.card_eq_fintype_card,← sq] at hl
  change (GI.FiniteAlgebra.Transport.asMembers (listGroup l) l rfl).length ≤ s^12
  rw [GI.FiniteAlgebra.Transport.asMembers,List.length_map,List.length_attach]
  exact hl.trans ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm)

end Envelope
end GI.Vector.Affine.Frame
