module

public import GIReduce.Vector.Affine.Descent.Frame

@[expose] public section

/-!
# Invariant cuts with bounded row width

Any spanning row list can be reduced at the original width. Both
new coordinate systems preserve that bound. Their dimensions add,
and the vector-space cardinalities cannot increase.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Transport Module

universe u v w
variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P d}

namespace Frame

structure Cut (N : Frame.{u,v} p P d) where
  rows : List N.V
  short : rows.length ≤ N.width
  stable : N.action.Stable (rowSpan (ZMod p) rows)
  nonzero : rowSpan (ZMod p) rows ≠ ⊥
  proper : rowSpan (ZMod p) rows ≠ ⊤

def cut (rs : List N.V) (hs : N.action.Stable (rowSpan (ZMod p) rs))
    (hn : rowSpan (ZMod p) rs ≠ ⊥) (hp : rowSpan (ZMod p) rs ≠ ⊤) : N.Cut :=
  let he := (echelon_correct rs N.coords.tests (fun v _ => N.coords.separates v)).1
  ⟨echelon rs N.coords.tests,(echelon_length _ _).trans (le_max_right _ _),
    by rw [he]; exact hs,by rw [he]; exact hn,by rw [he]; exact hp⟩

namespace Cut

variable (C : N.Cut)

abbrev U := rowSpan (ZMod p) C.rows

def lower := N.change (N.action.subaction C.U C.stable) (N.coords.inside C.rows)
  (N.action.factors_subaction C.U C.stable)

def upper :=
  let _ := Finite.of_surjective C.U.mkQ C.U.mkQ_surjective
  N.change (N.action.quotient C.U C.stable) (N.coords.outside C.rows)
    (N.action.factors_quotient C.U C.stable)

theorem lower_pos : 0 < C.lower.dimension :=
  C.lower.dimension_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr C.nonzero)

theorem upper_pos : 0 < C.upper.dimension :=
  C.upper.dimension_pos_iff.mpr (Submodule.Quotient.nontrivial_iff.mpr C.proper)

theorem sum_eq : C.lower.dimension + C.upper.dimension = N.dimension := by
  rw [dimension_eq,dimension_eq,dimension_eq,add_comm]
  exact C.U.finrank_quotient_add_finrank

theorem lower_lt : C.lower.dimension < N.dimension :=
  C.sum_eq ▸ Nat.lt_add_of_pos_right C.upper_pos

theorem upper_lt : C.upper.dimension < N.dimension :=
  C.sum_eq ▸ Nat.lt_add_of_pos_left C.lower_pos

theorem lower_width : C.lower.width ≤ N.width := by
  change max (N.coords.inside C.rows).gens.length (N.coords.inside C.rows).tests.length ≤ _
  rw [(N.coords.cut_lengths _).1,(N.coords.cut_lengths _).2.2.1]
  exact max_le C.short (le_max_right _ _)

theorem upper_width : C.upper.width = N.width := by
  change max (N.coords.outside C.rows).gens.length (N.coords.outside C.rows).tests.length = _
  rw [(N.coords.cut_lengths _).2.1,(N.coords.cut_lengths _).2.2.2]
  rfl

theorem lower_card : Nat.card C.lower.V ≤ Nat.card N.V :=
  Nat.card_le_card_of_injective _ C.U.subtype_injective

theorem upper_card : Nat.card C.upper.V ≤ Nat.card N.V :=
  Nat.card_le_card_of_surjective _ C.U.mkQ_surjective

end Cut
end Frame
end GI.Vector.Affine
