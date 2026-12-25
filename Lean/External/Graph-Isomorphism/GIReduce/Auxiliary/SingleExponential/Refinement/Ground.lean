module

public import GITheory.Auxiliary.SingleExponential.Refinement.Tracking
public import GITheory.Auxiliary.SingleExponential.Components.Fixed
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Fixed and variable coordinates in a comparison

The ambient ring, the charged subspace, the original source, the
readout and all their coordinates stay fixed. A step changes only
the two families, two offsets, two coefficient bases and one target.
No reduction of the permutation group is needed during this loop.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components

variable {F G O W : Type*} [Field F] [Group G] [Ring O] [Algebra F O]
    [Ring W] [Algebra F W]

open GI.Position.Batches

structure Ground (F O W : Type*) [Field F] [Ring O] [Algebra F O] [Ring W] [Algebra F W] where
  V : Submodule F O
  x : V
  read : O →ₗ[F] W
  ambient : IndexedBasis F O
  space : IndexedBasis F V
  residue : IndexedBasis F W

structure State (B : Ground F O W) (T : Set G) (Z : Set Wˣ) [Finite O] where
  P : Family F G O
  R : Family F G O
  invariant : Invariant P R B.V
  y : B.V
  exact : solutions P R B.x.val y.val = T
  link : Tracking P R B.x.val y.val Z
  right : link.right.map.read = B.read
  left : link.left.map.read = B.read
  a : IndexedBasis F P.coeff
  b : IndexedBasis F R.coeff

variable {B : Ground F O W} {T : Set G} {Z : Set Wˣ} [Finite O]

namespace State

variable (s : State B T Z)

abbrev RightSide := Right s.P s.R B.x.val s.y.val
abbrev LeftSide := Left s.P s.R B.x.val s.y.val

abbrev weight := s.a.1 + s.b.1

omit [Finite O] in
theorem width {D : Subalgebra F O} (d : IndexedBasis F D) : d.1 ≤ B.ambient.1 := by
  let _ := Module.Finite.of_basis B.ambient.2
  have h : finrank F D ≤ finrank F O := Submodule.finrank_le D.toSubmodule
  rwa [finrank_eq_card_basis d.2,finrank_eq_card_basis B.ambient.2,
    Fintype.card_fin,Fintype.card_fin] at h

omit [Finite O] in
theorem decrease {D E : Subalgebra F O} (d : IndexedBasis F D) (e : IndexedBasis F E)
    (lt : D < E) : d.1 < e.1 := by
  let _ := Module.Finite.of_basis e.2
  have h : finrank F D < finrank F E := by
    rw [← Subalgebra.finrank_toSubmodule,← Subalgebra.finrank_toSubmodule E]
    exact Submodule.finrank_lt_finrank_of_lt
      (show D.toSubmodule < E.toSubmodule from lt_of_le_not_ge lt.le (fun h => lt.not_ge h))
  rwa [finrank_eq_card_basis d.2,finrank_eq_card_basis e.2,Fintype.card_fin,Fintype.card_fin] at h

def cutRight (v : s.RightSide) (a : IndexedBasis F v.next.coeff) : State B T Z where
  P := v.next
  R := s.R
  invariant := ⟨fun x hx u hu => s.invariant.right x hx u (v.lt.le hu),s.invariant.left,
    fun g p r hp hr => s.invariant.move g p r (v.restrict g p hp) hr⟩
  y := ⟨_,s.invariant.right _ s.y.property _ ((s.P.one_iff _).mp
    (by simpa only [inv_one] using s.P.inverse v.one))⟩
  exact := v.right_exact.trans s.exact
  link := s.link.onRight v
  right := s.right
  left := s.left
  a := a
  b := s.b

def cutLeft (v : s.LeftSide) (b : IndexedBasis F v.next.coeff) : State B T Z where
  P := s.P
  R := v.next
  invariant := ⟨s.invariant.right,fun x hx u hu => s.invariant.left x hx u (v.lt.le hu),
    fun g p r hp hr => s.invariant.move g p r hp (v.restrict g r hr)⟩
  y := ⟨_,s.invariant.left _ s.y.property _ ((s.R.one_iff _).mp v.one)⟩
  exact := v.left_exact.trans s.exact
  link := s.link.onLeft v
  right := s.right
  left := s.left
  a := s.a
  b := b

theorem right_drop (v : s.RightSide) (a : IndexedBasis F v.next.coeff) :
    (s.cutRight v a).weight < s.weight := Nat.add_lt_add_right (decrease a s.a v.lt) _

theorem left_drop (v : s.LeftSide) (b : IndexedBasis F v.next.coeff) :
    (s.cutLeft v b).weight < s.weight := Nat.add_lt_add_left (decrease b s.b v.lt) _

end State

end GI.Auxiliary.SingleExponential.Refinement
