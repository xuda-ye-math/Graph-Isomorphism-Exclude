module

public import GIReduce.Vector.Affine.Digit.State
public import GITheory.Vector.Affine.Principal.ScalarCyclic
public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# A cyclic quotient of the row stabilizer

Its kernel consists of elements fixing the selected source vector.
In particular it contains the kernel of the original linear action
restricted to the row stabilizer. This gives the composition bound
without any assumption on the original permutation cover.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem.Violation

variable {T : C.Problem v} (z : T.Violation)

abbrev L := T.outer.stabilizer z.i

theorem row_index : z.L.index ≤ N.dimension :=
  (Selection.index_stabilizer _ _).trans ((Nat.card_fin _).le.trans C.bound)

theorem fixed (g : z.L) : C.outer.act z.i g.val.val = z.i := g.property

def route : z.L →* C.child.G where
  toFun g := C.route z.i g.val.val
  map_one' := C.route_one z.i
  map_mul' g h := by
    change C.route z.i (g.val.val*h.val.val) = _
    rw [C.route_mul,z.fixed]

abbrev x := C.row v z.i

theorem onLine (g : C.child.G) (hg : g ∈ z.route.range) :
    C.child.action.act g z.x ∈ C.child.action.line C.child.opBasis z.x := by
  obtain ⟨a,rfl⟩ := hg
  apply C.child.action.ann_le_line _ C.simple z.nonzero
  have he := T.stable_at a.val z.i
  rw [show T.outer.act z.i a.val = z.i from a.property] at he
  exact he.ge

noncomputable section

abbrev Line := C.child.action.line C.child.opBasis z.x

def scalar : LinearRight (ZMod p) z.L z.Line :=
  (C.child.action.onLine C.child.opBasis z.x z.route.range z.onLine).comap z.route.rangeRestrict

theorem cyclic : IsCyclic z.scalar.left.range := by
  let ρ := C.child.action.onLine C.child.opBasis z.x z.route.range z.onLine
  have ht : IsCyclic ρ.left.range := C.child.action.onLine_cyclic C.child.opBasis z.x
    z.route.range z.onLine (C.child.endomorphism_field C.simple
      (C.child.dimension_pos_iff.mp C.positive)) z.nonzero
  have hl : z.scalar.left.range ≤ ρ.left.range := by
    rintro _ ⟨a,rfl⟩
    refine ⟨z.route.rangeRestrict a,LinearEquiv.ext fun y => ?_⟩
    rw [ρ.left_apply,z.scalar.left_apply,← map_inv]
    rfl
  exact isCyclic_of_injective (Subgroup.inclusion hl) (Subgroup.inclusion_injective _)

theorem kernel (g : z.L) :
    z.scalar.left g = 1 ↔ C.child.action.act (z.route g) z.x = z.x :=
  (z.scalar.left_eq_one g).trans (C.child.action.onLine_stabilizer _ _ _ z.onLine (z.route.rangeRestrict g))

def original := N.action.left.comp (T.S.subtype.comp z.L.subtype)

theorem bounded : GammaHat d z.scalar.left.range := by
  have hl : z.original.range ≤ N.action.left.range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val.val,rfl⟩
  refine bounded_image z.original _ (GammaHat.of_injective (Subgroup.inclusion hl)
    (Subgroup.inclusion_injective _) N.bounded) ?_
  intro g hg
  apply (z.kernel g).mpr
  have he := C.row_act v z.i g.val.val
  rw [(N.action.left_eq_one g.val.val).mp hg,z.fixed] at he
  exact he.symm

end

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
