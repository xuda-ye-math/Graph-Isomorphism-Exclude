module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Level

@[expose] public section

/-!
# Commuting and bounded-width branches

On the intersection the original subgroup is retained. The quotient
inherits the subgroup returned by that intersection. The block family
is transported to the quotient before the subgroup restriction, which
leaves the ordered vectors of each transported block unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost
open Solvable.Control (forward price bound room short_bound compressed)

open GI.FiniteAlgebra

namespace Level

variable {h : ℕ} (old : Level h)

include old

set_option maxHeartbeats 700000 in
theorem commuting : Commutative (h+1) := by
  intro X D c hn hD ha fit ht
  have hs : Dispatch.Frame.SimpleChoice.fits X.N ((selector X).abelian X.N hn ha) :=
    X.N.abelian_fits hn ha
  have step : ∀ z, valid (prepend 2
      (forward X.packet (simple X ((selector X).abelian X.N hn ha)) z)) :=
    fun z => Abelian.ok ⟨⟨X,hn,z⟩,ha⟩
  erw [Dispatch.Engine.abelian]
  cases he : (selector X).abelian X.N hn ha with
  | base s =>
    rw [he] at step
    exact Ticket.terminal (X := X) fit hn s (step _)
  | cut C =>
    rw [he] at step hs
    refine Ticket.divide (X := X) fit hn hD 2 X.packet (SizeBound.abelian fit)
      C hs 2 (by decide) (Codec.nat.put 2) (tag_length X.toFrame c 2 le_rfl)
      C.lower.dimension C.upper.dimension C.sum_eq.le _ _ (step _) ?_ ?_
    · have le : C.lower.dimension ≤ h := by have := C.lower_lt; omega
      exact old.commutative (X.lower C) D c C.lower_pos (C.lower_lt.le.trans hD)
        (C.lower_abelian ha) ((fit.lower C hs).weaken (Nat.le_succ _)) le
    · intro b tiny
      have le : C.upper.dimension ≤ h := by have := C.upper_lt; omega
      exact old.commutative (X.second C b) D c C.upper_pos (C.upper_lt.le.trans hD)
        ((Dispatch.Frame.Section.inside (N := C.upper) b.generators).abelian
          (C.upper_abelian ha)) tiny le

omit old in
theorem width_pos (X : Job) (hn : 0 < X.N.dimension) (k : ℕ) (B : X.N.Family k) :
    0 < k := by
  by_cases h : X.N.dimension ≤ k
  · exact hn.trans_le h
  · exact (B.cut (Nat.lt_of_not_ge h)).lower_pos.trans_le (B.cut_small _)

set_option maxHeartbeats 900000 in
theorem narrowing : Restricted (h+1) := by
  intro X D c hn hD k B fit ht hk hb
  have step : ∀ z, valid (prepend 3
      (forward (narrowBody X k B) (reduce X k B) z)) :=
    fun z => Narrow.ok ⟨X,k,B,z⟩
  have pos : 0 < X.N.dimension*k^29 := Nat.mul_pos hn (pow_pos (width_pos X hn k B) _)
  have size := SizeBound.narrow (X := X) fit k B hk hb
  rw [narrow_eq] at size ⊢
  erw [Dispatch.Engine.narrow]
  split
  next hs =>
    simp only [reduce,dite_eq_left hs] at step
    have t := old.regular X D c hn hD (fit.weaken (Nat.le_succ _)) (by omega)
    refine Ticket.enter (X := X) fit (step _) size t.short t.trace ?_
    have he := Solvable.Control.price.mono h (Dispatch.Engine.pay hs)
    have hm := Solvable.Control.price.next h pos
    omega
  next hs =>
    let C := B.cut (Nat.lt_of_not_ge hs)
    have pay : C.lower.dimension*k^29 + C.upper.dimension*k^29 ≤ X.N.dimension*k^29 := by
      rw [← add_mul,C.sum_eq]
    simp only [reduce,dite_eq_right hs] at step
    have family := hb.upper C
    have header := Scale.narrowHeader (F := (X.upper C).toFrame)
      (fit.fit.upper C) k (B.upper C) hk family
    refine Ticket.divide (X := X) fit pos hD 3 (narrowBody X k B) size C (hb.cut _)
      1 (by decide) (narrowHeader (X.upper C).toFrame k (B.upper C)) header
      (C.lower.dimension*k^29) (C.upper.dimension*k^29) pay _ _ (step _) ?_ ?_
    · have hl : C.lower.dimension ≤ k := B.cut_small _
      have le : 4*C.lower.dimension + 1 ≤ h := by omega
      have t := old.regular (X.lower C) D c C.lower_pos (C.lower_lt.le.trans hD)
        ((fit.lower C (hb.cut _)).weaken (Nat.le_succ _)) le
      exact t.mono (Solvable.Control.price.mono h (Dispatch.Engine.pay hl))
    · intro b tiny
      have le : C.upper.dimension + 3*k + 2 ≤ h := by have := C.upper_lt; omega
      let R := Dispatch.Frame.Section.inside (N := C.upper) b.generators
      exact old.restricted (X.second C b) D c C.upper_pos (C.upper_lt.le.trans hD)
        k (R.preserve (B.upper C)) tiny le hk (family.preserve R)

end Level

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
