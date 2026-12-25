module

public import GITheory.Table.Label.Weights

@[expose] public section

/-!
# Reading a terminal label as a point

The common-restriction subgroup K ensures that two labels on the same
side coincide exactly when their marked points coincide. Each row can
therefore be located by searching its marked point, and movement of
labels implies movement of those points.
-/

namespace GI.Tables.Label.Point

variable {H I J : Type} [Group H] {M K : Subgroup H} (p : Point M K)
    (L : Side H I) (R : Side H J)

def mark (i : I) := p.action.act p.atPoint (L.label i)

def lookup (x : Fin p.size) := L.rows.find? fun i => decide (p.mark L i = x)

theorem found {x : Fin p.size} {i : I} (h : p.lookup L x = some i) :
    i ∈ L.rows ∧ p.mark L i = x :=
  ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun j => decide (p.mark L j = x)) h)⟩

theorem absent {x : Fin p.size} (h : p.lookup L x = none) {i : I} (hi : i ∈ L.rows) :
    p.mark L i ≠ x := fun he => List.find?_eq_none.mp h _ hi (decide_eq_true he)

theorem fixed_iff (a b : H) :
    Same (p.action.stabilizer p.atPoint) a b ↔
      p.action.act p.atPoint a = p.action.act p.atPoint b := by
  rw [Same, RightAction.mem_stabilizer, p.action.act_mul, p.action.act_eq_iff, inv_inv, eq_comm]

theorem injective (hd : L.Distinct M) (hc : L.Common K) {i j : I}
    (hi : i ∈ L.rows) (hj : j ∈ L.rows) (h : p.mark L i = p.mark L j) : i = j :=
  hd.2 hi hj (p.detect ⟨hc hi hj,(p.fixed_iff _ _).mpr h⟩)

theorem at_mark (hd : L.Distinct M) (hc : L.Common K) {i : I} (hi : i ∈ L.rows) :
    p.lookup L (p.mark L i) = some i := by
  cases h : p.lookup L (p.mark L i) with
  | none => exact (p.absent L h hi rfl).elim
  | some j =>
    obtain ⟨hj,he⟩ := p.found L h
    exact congrArg some (p.injective L hd hc hj hi he)

theorem moves {i : I} {j : J} {g : H} (h : Same M (L.label i * g) (R.label j)) :
    p.action.act (p.mark L i) g = p.mark R j := by
  have he := (p.fixed_iff _ _).mp (h.mono p.fixed)
  rw [p.action.act_mul] at he
  exact he

end GI.Tables.Label.Point
