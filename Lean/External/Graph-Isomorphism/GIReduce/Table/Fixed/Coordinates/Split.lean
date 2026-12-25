module

public import GIReduce.Table.Fixed.Coordinates.Reach
public import GIReduce.Table.Fixed.Direct
public import GIReduce.Table.Fixed.Joint.Coordinates
public import GITheory.Table.Fixed.Coordinates.Numbering
public import GITheory.Table.Fixed.Coordinates.Read

@[expose] public section

/-!
# Two-way factor coordinates and a single factor order test

All coordinate maps are computed from a lifted element. Sifting also
gives the order of one simple factor. The small branch numbers this
factor outright. Only the large branch requires a natural alternating
identification, whose existence follows from the bound on other types.
-/

namespace GI.Tables.Fixed.Joint.Section.Seed

open GI.Simple

variable {H : Type} [Group H] {d s a b : ℕ} {x : Section d s H} (w : x.Seed)

def copies : Copies x.project w.bundle where
  low := x.relations
  kernel := x.kernel_generated
  root := w.gens
  generates := by rw [w.generated]; rfl
  move i := (x.move (w.pos i)).toMonoidHom
  compat i g _ := x.move_project (w.pos i) g

theorem pair_length (i : w.Index) :
    (w.copies.swapped i).length ≤ s ^ 2 * s ^ 2 + 3 * s ^ 2 := by
  rw [w.copies.swapped_length]
  exact Nat.add_le_add (Nat.mul_le_mul w.covers.1 w.short)
    (Nat.mul_le_mul_left _ x.short_relations)

abbrev upperMembership : DecidablePred (· ∈ x.U) :=
  fun g => decidable_of_iff (Fibers.member x.base x.factor.upper g = true)
    ((Fibers.member_spec x.base _ _).trans (by rw [x.factor.high]))

def split : x.S ≃* (w.Index → w.T) :=
  letI := upperMembership (x := x)
  w.copies.equivalence x.permutation x.faithful x.factor.chief.strict.le

def order : ℕ :=
  (Scope.self x.upperBase).order w.gens / (Scope.self x.upperBase).order x.relations

theorem exact_order : w.order = Nat.card w.T := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  rw [order,Scope.order_exact,Scope.order_exact,w.generated,x.kernel_generated,
    ← Numbering.order x.project w.K w.above,Nat.mul_div_cancel_left _ Nat.card_pos]
  rfl

def generators := Tables.inside w.T (w.gens.map x.project) (by rw [listGroup_map,w.generated]; rfl)

theorem generates : listGroup w.generators = ⊤ := inside_generates _ _ _

theorem length_generators : w.generators.length ≤ s ^ 2 := by
  simp only [generators,Tables.inside,List.length_map,List.length_attach]
  exact w.short

def number : w.T ≃ Fin w.order :=
  letI : Finite H := Finite.of_injective x.base.action x.base.injective
  letI : DecidablePred (· ∈ x.B) :=
    fun g => decidable_of_iff (Fibers.member x.base x.factor.lower g = true)
      ((Fibers.member_spec x.base _ _).trans (by rw [x.factor.low]))
  Numbering.number w.generators w.order w.generates w.exact_order.symm

def numbered : NumberedFactor x where
  T := w.T
  count := w.reps.length
  positive := w.positive
  coordinates := w.split
  size := w.order
  number := w.number

def letters {v : ℕ} (hv : 7 ≤ v) (j : w.T ≃* alternatingGroup (Fin v)) : LettersFactor x where
  count := w.reps.length
  positive := w.positive
  v := v
  large := hv
  coordinates := w.split.trans (MulEquiv.piCongrRight fun _ => j)

theorem large (bound : SmallPresentations.{0} d (Scales.mk d).P a b)
    (h : (Scales.mk d).P ^ sparseExponent a b < w.order) : NaturalAlternating w.T := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  exact Coordinates.large_alternating (x := x) bound w.positive w.split (h.trans_eq w.exact_order)

end GI.Tables.Fixed.Joint.Section.Seed
