module

public import GIReduce.Algebra.Finite.Cost.Bounds.Frame

@[expose] public section

/-!
# Invariants for the subspace and bounded-width inputs

Endpoint calculations keep the source and target list lengths.
The spare square in a subspace frame pays for endomorphism coordinates
on the single transition from subspace to affine transport.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {k : ℕ}
    {N : Frame.{u,v} p P} {c : Capacity P}

structure SmallRows (c : Capacity P) {N : Frame.{u,v} p P} (x : Rows N) : Prop where
  square : N.width^2 ≤ c.b
  source : x.rs.length ≤ c.b
  target : x.ts.length ≤ c.b

structure FamilySize (c : Capacity P) {N : Frame.{u,v} p P} {k : ℕ} (B : N.Family k) : Prop where
  size : B.size ≤ c.b^2
  lengths : ∀ i, (B.block i).length ≤ N.width

namespace SmallRows

variable {x : Rows N} (e : SmallRows c x)
include e

theorem restrict (s : List N.G) (w : N.G) : SmallRows c (x.restrict s w) :=
  ⟨e.square,e.source,(List.length_map ..).le.trans e.target⟩

omit e in
theorem inner_length (C : N.Cut) (rs : List N.V) : (Rows.inner C rs).length = rs.length := by
  rw [Rows.inner,Coordinates.innerRows,List.length_map,List.length_attach,RowSpace.intersect_length]

theorem interior (C : N.Cut) (hc : C.rows.length ≤ N.width) : SmallRows c (x.interior C) := by
  refine ⟨(Nat.pow_le_pow_left (lower_width C hc) _).trans e.square,?_,?_⟩
  · exact (inner_length C x.rs).le.trans e.source
  · exact (inner_length C x.ts).le.trans e.target

theorem exterior (C : N.Cut) : SmallRows c (x.exterior C) := by
  refine ⟨by rw [upper_width]; exact e.square,?_,?_⟩
  · exact (List.length_map ..).le.trans e.source
  · exact (List.length_map ..).le.trans e.target

end SmallRows

namespace FamilySize

variable {B : N.Family k} (e : FamilySize c B)
include e

theorem upper (C : N.Cut) : FamilySize c (B.upper C) := by
  refine ⟨e.size,fun i => ?_⟩
  rw [upper_width]
  exact (List.length_map ..).le.trans (e.lengths i)

theorem preserve (R : N.Section) : FamilySize c (R.preserve B) := by
  cases R with
  | all => exact e
  | inside _ => exact ⟨e.size,e.lengths⟩

theorem cut (h : k < N.dimension) : (B.cut h).rows.length ≤ N.width :=
  e.lengths (B.first h)

end FamilySize

end GI.FiniteAlgebra.Dispatch.Cost
