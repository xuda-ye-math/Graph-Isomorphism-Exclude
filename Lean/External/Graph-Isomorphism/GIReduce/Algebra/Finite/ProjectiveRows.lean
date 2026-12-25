module

public import GITheory.Algebra.Finite.Projective
public import GIReduce.Algebra.Finite.CyclicUnit

@[expose] public section

/-!
# Row lists for the endomorphism encoding

Pair every input vector with every coordinate functional. Their rank-one
maps generate all endomorphisms with image in the source span. An arbitrary
right tail and a subgroup cover may be incorporated in a single transport
request. No lifted scalar factors appear in the equations.
-/

noncomputable section

namespace GI.FiniteAlgebra.ProjectiveRight

open Module

variable {K G H V : Type*} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]
  (ρ : ProjectiveRight K G V) {n : ℕ} (b : Basis (Fin n) K V) (rs ts : List V)

def endRows : List (End K V) :=
  rs.flatMap fun v => (List.finRange n).map fun i => (b.coord i).smulRight v

theorem endRows_length : (endRows b rs).length = rs.length*n := by
  induction rs with
  | nil => simp [endRows]
  | cons v rs ih =>
    rw [endRows, List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
      ← endRows, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem endRows_correct : rowSpan K (endRows b rs) = intoSpace (rowSpan K rs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro T hT
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hT
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact fun x => (rowSpan K rs).smul_mem (b.coord i x) (row_mem hv)
  · intro T hT
    have he : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    let f : V →ₗ[K] End K V := LinearMap.smulRightₗ (b.coord i)
    have hs : rowSpan K rs ≤ (rowSpan K (endRows b rs)).comap f := by
      apply Submodule.span_le.mpr
      intro y hy
      exact row_mem (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)
    exact hs (hT (b i))

theorem endRows_iff (g : G) :
    ρ.conjugation.subspaces.act (rowSpan K (endRows b rs)) g = rowSpan K (endRows b ts) ↔
      ρ.subspaces.act (rowSpan K rs) g = rowSpan K ts := by
  rw [endRows_correct, endRows_correct, ρ.exact_iff]

def shiftedRows (t : G) : List (End K V) :=
  endRows b (ts.map (ρ.act t⁻¹).toLinearMap)

theorem shiftedRows_length (t : G) : (shiftedRows ρ b ts t).length = ts.length*n := by
  rw [shiftedRows, endRows_length, List.length_map]

theorem shiftedRows_iff (f : H →* G) (t : G) (h : H) :
    (ρ.comap f).conjugation.subspaces.act (rowSpan K (endRows b rs)) h =
      rowSpan K (shiftedRows ρ b ts t) ↔
      ρ.subspaces.act (rowSpan K rs) (f h * t) = rowSpan K ts := by
  rw [shiftedRows, endRows_iff, rowSpan_map, RightAction.act_mul, ρ.subspaces.act_eq_iff _ _ t, eq_comm]
  rfl

variable {A : Type*} [Ring A] [Algebra K A] [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
  {m : ℕ} (a : Basis (Fin m) K A)
  (hc : ∀ g x (r : A), ρ.act g (MulOpposite.op r • x) = MulOpposite.op r • ρ.act g x)

include hc in
theorem cyclic_map (v : V) (g : G) :
    ρ.subspaces.act (rowSpan K (cyclicRows a v)) g = rowSpan K (cyclicRows a (ρ.act g v)) := by
  change (rowSpan K _).map (ρ.act g).toLinearMap = _
  ext z
  rw [Submodule.mem_map, cyclicRows_correct, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ((cyclicRows_correct _ _ _).mp hx)
    exact ⟨r,(hc g v r.unop).symm⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r • v,(cyclicRows_correct _ _ _).mpr (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩),
      hc g v r.unop⟩

include hc in
theorem mixed_iff (v w : V) (f : H →* G) (t : G) (h : H) :
    (ρ.comap f).conjugation.subspaces.act (rowSpan K (endRows b (cyclicRows a v))) h =
      rowSpan K (shiftedRows ρ b (cyclicRows a w) t) ↔
      ∃ u : Aˣ, MulOpposite.op u.val • ρ.act (f h * t) v = w := by
  rw [ρ.shiftedRows_iff, ρ.cyclic_map a hc, cyclicRows_iff]

end GI.FiniteAlgebra.ProjectiveRight
