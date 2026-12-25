module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Intertwiner
public import GIReduce.Algebra.Finite.Centralizer
public import GIReduce.Position.Batches.Generated

@[expose] public section

/-!
# Centralizing lifts by homogeneous equations

Take the translated coefficient rows, impose the commutator tests
against the ordered coefficient basis, and use the first nonzero
output of elimination. Simplicity makes this output invertible.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G M : Type*} [Field F] [Group G] [Ring M] [Algebra F M]
    (E : Family F G M) {m n : ℕ} (a : Basis (Fin m) F E.coeff)
    (b : Basis (Fin n) F M) (g : G)

def translated := ((List.finRange m).map a).map
  ((LinearMap.mulRight F (E.lift g).val).comp E.coeff.val.toLinearMap)

theorem translated_iff (z : M) :
    z ∈ rowSpan F (translated E a g) ↔ z*((E.lift g)⁻¹).val ∈ E.coeff := by
  rw [translated,row_span_map,rowSpan_basis,Submodule.map_top,LinearMap.mem_range]
  constructor
  · rintro ⟨u,rfl⟩
    change u.val*(E.lift g).val*((E.lift g)⁻¹).val ∈ E.coeff
    rw [mul_assoc,Units.mul_inv,mul_one]
    exact u.property
  intro h
  exact ⟨⟨_,h⟩,by
    change z*((E.lift g)⁻¹).val*(E.lift g).val = z
    rw [mul_assoc,Units.inv_mul,mul_one]⟩

theorem central_iff (z : M) :
    z ∈ Subalgebra.centralizer F (Set.range fun i => (a i).val) ↔
      ∀ u ∈ E.coeff, Commute z u := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h t ht
    let r := (commutatorMap F z).comp E.coeff.val.toLinearMap
    have e : rowSpan F ((List.finRange m).map a) ≤ r.ker := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact sub_eq_zero.mpr (h (a i).val (Set.mem_range_self i)).symm
    rw [rowSpan_basis] at e
    exact sub_eq_zero.mp (show z*t - t*z = 0 from
      LinearMap.mem_ker.mp (e (Submodule.mem_top (x := (⟨t,ht⟩ : E.coeff)))))
  rintro h _ ⟨i,rfl⟩
  exact (h _ (a i).property).symm.eq

variable [DecidableEq F]

def rows := kernelRows (translated E a g) (centralTests b fun i => (a i).val)

theorem length : (rows E a b g).length = m := by
  simp [rows,kernelRows_length,translated]

theorem correct (z : M) : z ∈ rowSpan F (rows E a b g) ↔ Intertwines E g z := by
  have linear (c : M → F) (hc : c ∈ centralTests b fun i => (a i).val) :
      LinearOnSpace ⊤ c := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact linearOnSpace_of_linearMap _ _
  rw [rows,kernelRows_correct linear le_top,translated_iff,centralTests_exact,central_iff]
  rfl

variable [Finite M] [IsSimpleRing E.coeff] [Group.IsPerfect G]

open Classical in
def pick := (rows E a b g).find? fun z => decide (z ≠ 0)

theorem some_pick : (pick E a b g).isSome := by
  classical
  by_contra h
  have hn : pick E a b g = none := Option.not_isSome_iff_eq_none.mp h
  have le : rowSpan F (rows E a b g) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    intro z hz
    exact (Submodule.mem_bot F).mpr (of_not_not fun e =>
      List.find?_eq_none.mp hn z hz (decide_eq_true e))
  obtain ⟨z,hz,ne⟩ := nonzero E g
  exact ne ((Submodule.mem_bot F).mp (le ((correct E a b g z).mpr hz)))

omit [Finite M] [IsSimpleRing E.coeff] [Group.IsPerfect G] in
theorem pick_spec {z : M} (he : pick E a b g = some z) : Intertwines E g z ∧ z ≠ 0 := by
  classical
  unfold pick at he
  exact ⟨(correct E a b g z).mp (row_mem (List.mem_of_find?_eq_some he)),
    of_decide_eq_true (List.find?_some (p := fun t => decide (t ≠ 0)) he)⟩

def solve : Adjusted E g :=
  let z := pick E a b g
  let h := some_pick E a b g
  let s := pick_spec E a b g (Option.some_get h).symm
  adjust E g (z.get h) s.1 s.2

end GI.Auxiliary.SingleExponential.Rectangle
