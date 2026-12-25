module

public import GIReduce.Vector.Affine.Entries.Cell
public import GITheory.Table.Fixed.Coordinates.Numbering
public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# Numerical presentation data

Both the cover degree and the quotient order are computed without
enumerating the cover. The point numbering below will also serve as
the domain for the three-cycle search.
-/

namespace GI.Vector.Affine.Frame

open Service

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,v} p P d)

def enumPoints : P ≃ Fin N.domain.points.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (N.domain.covers x)⟩
  invFun := N.domain.points.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf N.domain.nodup i)

def number : P ≃ Fin (Fintype.card P) := N.enumPoints.trans (finCongr N.domain.length)

def numbered : RightAction N.G (Fin (Fintype.card P)) where
  act i g := N.number (N.π.act (N.number.symm i) g)
  act_one i := by rw [N.π.act_one,N.number.apply_symm_apply]
  act_mul i g h := by rw [N.number.symm_apply_apply,N.π.act_mul]

def numberedDomain : Domain N.G (Fin (Fintype.card P)) where
  ρ := N.numbered
  faithful := by
    intro g h e
    apply N.faithful
    ext x
    have he := DFunLike.congr_fun e (N.number x)
    change N.number (N.π.act (N.number.symm (N.number x)) g⁻¹) =
      N.number (N.π.act (N.number.symm (N.number x)) h⁻¹) at he
    rwa [N.number.symm_apply_apply,N.number.injective.eq_iff] at he
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

end GI.Vector.Affine.Frame

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

variable [DecidableEq P] (i : w.Index)

def order : ℕ := N.domain.order (w.factorGens i) / N.domain.order w.lower.gens

theorem exact_order : w.order i = Nat.card (w.image i) := by
  have he := Numbering.order w.q (w.lift i) (w.q.ker_le_comap _)
  rw [w.lift_image,show w.q.ker = w.B from QuotientGroup.ker_mk' _] at he
  rw [order,N.domain.order_eq,N.domain.order_eq,w.factorGens_eq,w.lower.generated,
    ← he,Nat.mul_div_cancel_left _ Nat.card_pos]

abbrev imageEq : DecidableEq (w.image i) :=
  letI : DecidablePred (· ∈ w.B) :=
    fun g => decidable_of_iff (N.domain.member w.lower.gens g = true)
      ((N.domain.member_iff _ _).trans (by rw [w.lower.generated]))
  inferInstanceAs (DecidableEq (w.image i))

end GI.Vector.Affine.Job.Seed
